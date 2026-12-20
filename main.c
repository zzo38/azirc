#if 0
gcc -g -O0 -o ~/bin/azirc main.c -lssl -lcrypto -lpcre2-8
exit
#endif

#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <alloca.h>
#include <arpa/inet.h>
#include <err.h>
#include <errno.h>
#include <linux/prctl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <openssl/bio.h>
#include <openssl/ssl.h>
#include <pcre2.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

typedef struct {
  const char*name;
  void(*call)(int,char**);
} CommandInfo;

typedef struct {
  const char*name;
  uint32_t offset;
} MacroInfo;

typedef struct {
  pcre2_code*patt;
  char name[8];
  union {
    char*sub;
    void(*call)(int,char**);
    uint32_t offset;
  } ext;
  uint16_t flag;
  uint8_t group;
  uint8_t act;
} FilterInfo;

typedef struct {
  uint32_t offset,length;
  uint8_t kind,command;
  char date[16]; // YYYYMMDDHHMMSS..
} ScrollbackLine;

typedef struct {
  short len,prelen;
  char*data;
} HistoryLine;

#define COMMAND_SLASH 0x01
#define COMMAND_AT 0x02
#define COMMAND_BANG 0x04
#define COMMAND_TAB 0x08

#define SCRBACK_REMOTE 0x01
#define SCRBACK_SYSTEM 0x02
#define SCRBACK_MARKED 0x04
#define SCRBACK_COMMAND 0x08
#define SCRBACK_PASSWORD 0x10
#define SCRBACK_LOG 0x20
#define SCRBACK_EXCLUDE 0x40
#define SCRBACK_DAYGROUP 0x80

#define FILTER_REMOTE 0x0001
#define FILTER_INPUT 0x0002
#define FILTER_MACRO 0x0008
#define FILTER_ALTVIEW 0x0010
#define FILTER_INVERT 0x4000
#define FILTER_ENABLE 0x8000

#define ITEMTIME_NONE 0
#define ITEMTIME_TIME 1
#define ITEMTIME_DATETIME 2
#define ITEMTIME_DAYGROUP 3

#define AUTO_PONG 0x0001
#define AUTO_TIME 0x0002
#define AUTO_VERSION 0x0004
#define AUTO_CHANNEL 0x0008

enum {
  COLOR_BACKGROUND=0,
  COLOR_NORMAL=1,
  COLOR_MIDLINE=2,
  COLOR_MIDLINE_A=3,
  COLOR_MIDLINE_B=4,
  COLOR_ENTRY_PREFIX=5,
  COLOR_NAME=6,
  COLOR_TEXT=7,
  COLOR_SYSTEM=8,
  COLOR_TIME=9,
  COLOR_DATE=10,
  COLOR_COMMAND=11,
  COLOR_COLON=12,
  COLOR_SLASH_COMMAND=13,
  COLOR_CONTROL_CHAR=14,
  COLOR_OWN_PREFIX=15,
  COLOR_MIDLINE_TIME=16,
  COLOR_TAB_COMMAND=17,
  COLOR_PASSWORD=18,
  COLOR_MARKED=19,
  COLOR_WRAP=20,
  NCOLORS
};

enum {
  EVENT_TTY,
  EVENT_CLIENT,
};

enum {
  ACT_NONE=0,
  ACT_REPLACE,
  ACT_REPLACEG,
  ACT_EXEC,
  ACT_EXECG,
  ACT_COMMAND,
  ACT_USTATUS,
  ACT_MACRO,
};

enum {RETRY_NONE,RETRY_CONNECT,RETRY_WRITE};

#define READBUFSIZE 10000
#define WRITEBUFSIZE 12000

static struct termios orig_setup_tty;
static volatile char window_changed=1;
static volatile char child_status=0;
static int epollfd=-1;
static struct epoll_event epollev;
static BIO*bio;
static pid_t childpid=-1;
static FILE*configfile;
static char noconfig;
static short ttyrows=25;
static short ttycols=80;
static short botrows=2;
static short midrow=22;
static short maxentry=1024;
static char*entry;
static char*oldentry;
static short entrycur=0;
static short entrylen=0;
static uint8_t entryprelen=0;
static uint8_t colors_alloc[(NCOLORS+7)/8]={};
static char iesc[8];
static uint8_t iesclen=0;
static FILE*sysecho;
static char sysechobuf[3000];
static uint16_t sysechocur=0;
static char showcurtime=0;
static char showitemtime=ITEMTIME_NONE;
static SSL_CTX*sslctx;
static char midformat[512];
static FILE*logfile;
static char popened_logfile=0;
static clockid_t clockid=CLOCK_REALTIME;
static char inbuf[128];
static char overwriting=0;
static uint8_t*scrollback;
static uint32_t scrollsize=100000;
static ScrollbackLine*scrolllines;
static uint32_t nscrolllines=400;
static uint32_t firstline,lastline,viewline;
static uint8_t viewline1;
static char curchannel[256];
static MacroInfo*macros;
static int nmacros;
static char r_host[256];
static char r_port[16];
static uint8_t r_proto;
static char scroll_lock=0;
static char top_changed=0;
static char lastdate[8];
static char use_debug=0;
static char connstatus=0;
static char doretry=0;
static char readbuf[READBUFSIZE+2]; // add space for CRLF
static size_t readbufcur=0;
static char writebuf[WRITEBUFSIZE+2];
static size_t writebufcur=0;
static FilterInfo*filters;
static uint16_t nfilters;
static uint16_t automode=AUTO_PONG|AUTO_CHANNEL;
static char autochanpre[32]="!#&+";
static char autochansep[32]=", ";
static char userstatus[32];
static pcre2_match_data*matchdata;
static pcre2_match_context*matchcon;
static uint32_t novec=1;
static uint8_t filterresult[16];
static HistoryLine*history;
static int nhistory,lasthist,curhist;
static char tail_mac[3002];
static uint16_t tail_len;
static char tail_com;

#define FilterResult(qq) (filterresult[(qq)>>3]&(1<<((qq)&7)))
#define SetFilterResult(qq) (filterresult[(qq)>>3]|=(1<<((qq)&7)))
#define ClearFilterResult(qq) (filterresult[(qq)>>3]&=~(1<<((qq)&7)))

static char*colors[NCOLORS]={
  [COLOR_BACKGROUND]="40;37",
  [COLOR_NORMAL]="40;37",
  [COLOR_MIDLINE]="46;30",
  [COLOR_MIDLINE_A]="46;1;37",
  [COLOR_MIDLINE_B]="46;1;32",
  [COLOR_ENTRY_PREFIX]="40;1;35",
  [COLOR_NAME]="40;36",
  [COLOR_TEXT]="40;37",
  [COLOR_SYSTEM]="44;1;36",
  [COLOR_TIME]="40;1;32",
  [COLOR_DATE]="40;1;32",
  [COLOR_COMMAND]="40;1;33",
  [COLOR_COLON]="40;1;34",
  [COLOR_SLASH_COMMAND]="40;1;33",
  [COLOR_CONTROL_CHAR]="45;30",
  [COLOR_OWN_PREFIX]="40;32",
  [COLOR_MIDLINE_TIME]="46;1;33",
  [COLOR_TAB_COMMAND]="40;1;37",
  [COLOR_PASSWORD]="40;31",
  [COLOR_MARKED]="43;1;30",
  [COLOR_WRAP]="40;33",
};

static const char autoname[16]="pTVc????????????";

#define X(x) static void cmd_##x(int,char**);
#include "command.inc"
#undef X
static const CommandInfo commands[]={
#define X(x) {#x,cmd_##x},
#include "command.inc"
#undef X
};
static const int ncommands=0
#define X(x) +1
#include "command.inc"
#undef X
;
#define DefineCommand(x) static typeof(cmd_##x(0,0)) cmd_##x(int argc,char**argv)

static void chld_act_function(int sig,siginfo_t*info,void*ucon) {
  if(info->si_code==CLD_STOPPED) child_status=(use_debug?3:1); else if(info->si_code!=CLD_CONTINUED) child_status=2;
}

static const struct sigaction chld_act={
  .sa_sigaction=chld_act_function,
  .sa_flags=SA_SIGINFO,
};

static void winch_act_function(int sig) {
  window_changed=1;
}

static const struct sigaction winch_act={
  .sa_handler=winch_act_function,
  .sa_flags=SA_RESTART,
};

static void send_line(const char*in,size_t len);

static FilterInfo*find_filter(const char*name) {
  int i;
  char k[8];
  snprintf(k,8,"%s",name);
  *strchrnul(k,'<')=0;
  *strchrnul(k,'>')=0;
  for(i=0;i<nfilters;i++) if(!strcmp(filters[i].name,k)) return filters+i;
  return 0;
}

static void log_time(char c) {
  struct timespec x={};
  if(logfile) {
    clock_gettime(clockid,&x);
    fprintf(logfile,"%c %lld %ld ",c,(long long)x.tv_sec,(long)x.tv_nsec);
  }
}

static void do_filters(uint32_t option,uint16_t what,const void*data,size_t len) {
  int i,j;
  FilterInfo*f;
  const char*s;
  memset(filterresult,0,16);
  for(i=0;i<nfilters;i++) {
    if(FilterResult('F')) return;
    ClearFilterResult('D');
    f=filters+i;
    if((f->flag&FILTER_ENABLE) && (f->flag&what)) {
      j=pcre2_match(f->patt,data,len,0,0,matchdata,matchcon);
      if(j==PCRE2_ERROR_CALLOUT) continue;
      if(j<0 && j!=PCRE2_ERROR_NOMATCH && j!=PCRE2_ERROR_PARTIAL) {
        f->flag&=~FILTER_ENABLE;
        fprintf(sysecho,"* Filter \"%s\" failed with PCRE error code %d\n",f->name,j);
        continue;
      }
      if((f->flag&FILTER_INVERT)?(j>=0):(j<0)) continue;
      if(s=(const void*)pcre2_get_mark(matchdata)) {
        if(*s=='+') for(s++;*s;s++) if(!(*s&~0x7F)) SetFilterResult(*s);
        else if(*s=='-') for(s++;*s;s++) if(!(*s&~0x7F)) ClearFilterResult(*s);
      }
      if(FilterResult('D')) f->flag&=~FILTER_ENABLE;
    }
  }
}

static int filter_callout(pcre2_callout_block*x,void*y) {
  const char*s=(const void*)x->callout_string;
  if(!s) return 0;
  if(s[-1]=='\'' && *s=='+') {
    for(s++;*s;s++) if(!(*s&~0x7F)) SetFilterResult(*s);
  } else if(s[-1]=='\'' && *s=='-') {
    for(s++;*s;s++) if(!(*s&~0x7F)) ClearFilterResult(*s);
  } else {
    fprintf(sysecho,"* Invalid callout in filter definition\n");
  }
  return 0;
}

static void log_send(uint8_t kind,uint8_t command,char*data,size_t len) {
  time_t t=time(0);
  struct tm r={};
  ScrollbackLine v={.kind=kind,.command=command,.offset=0,.length=len};
  ScrollbackLine*w;
  if((automode&AUTO_PONG) && (kind&SCRBACK_REMOTE) && !command) {
    if(len>5 && (data[0]=='P' || data[0]=='p') && (data[1]=='I' || data[1]=='i') && (data[2]=='N' || data[2]=='n') && (data[3]=='G' || data[3]=='g') && data[4]==' ') {
      data[1]+=6;
      send_line(data,len);
      return;
    }
  }
  if(!(kind&0x0A)) {
    do_filters(0,kind&SCRBACK_REMOTE?FILTER_REMOTE:FILTER_INPUT,data,len);
    if(FilterResult('L')) kind&=~SCRBACK_LOG;
    if(FilterResult('M')) kind|=SCRBACK_MARKED;
  } else {
    ClearFilterResult('S');
  }
  if(((kind&SCRBACK_LOG) || (!scrollback && (kind&SCRBACK_SYSTEM))) && logfile) {
    log_time(kind&SCRBACK_SYSTEM?'*':kind&SCRBACK_REMOTE?'<':'>');
    fwrite(data,1,len,logfile);
    fputc('\n',logfile);
  }
  if(!scrollback || !scrolllines || FilterResult('S')) return;
  localtime_r(&t,&r);
  snprintf(v.date,16,"%04d%02d%02d%02d%02d%02d",r.tm_year+1900,r.tm_mon+1,r.tm_mday,r.tm_hour,r.tm_min,r.tm_sec);
  if(v.length>scrollsize) v.length=scrollsize;
  if(scrolllines[lastline].length) {
    v.offset=scrolllines[lastline].offset+scrolllines[lastline].length;
    if(++lastline==nscrolllines) lastline=0;
    if(v.offset+v.length>scrollsize) v.offset=0;
    if(firstline==lastline && ++firstline==nscrolllines) firstline=0;
    try_again:
    w=scrolllines+firstline;
    if((w->offset>=v.offset && w->offset<v.offset+v.length) || (v.offset>=w->offset && v.offset<w->offset+w->length)) {
      if(++firstline==nscrolllines) firstline=0;
      if(firstline==lastline) v.offset=0; else goto try_again;
    }
    scrolllines[firstline].kind|=SCRBACK_DAYGROUP;
  }
  if(firstline==lastline || memcmp(lastdate,v.date,8)) {
    v.kind|=SCRBACK_DAYGROUP;
    memcpy(lastdate,v.date,8);
  }
  memcpy(scrollback+v.offset,data,v.length);
  scrolllines[lastline]=v;
  if(!scroll_lock && !(v.kind&SCRBACK_EXCLUDE)) viewline=lastline,viewline1=0;
  top_changed=1;
}

static void set_tty(void) {
  struct termios t={.c_iflag=IMAXBEL|BRKINT,.c_oflag=ONLCR};
  t.c_cflag=orig_setup_tty.c_cflag;
  t.c_cc[VMIN]=1;
  if(tcsetattr(0,TCSAFLUSH,&t)) err(1,"tcsetattr");
  puts("\x18\e%@\e[m\e[2J");
  fflush(stdout);
}

static inline int item_rows(const ScrollbackLine*x) {
  int n=x->length+"\x00\x09\x0F\x09"[showitemtime]+__builtin_popcount(x->command);
  if((x->kind&SCRBACK_EXCLUDE) || !x->length) return 0;
  if((x->kind&SCRBACK_MARKED) && !showitemtime) n++;
  if(!(x->kind&0x4B)) n++;
  return (n<0?0:(n+ttycols-2)/(ttycols-1)?:1)+((x->kind&SCRBACK_DAYGROUP)&&showitemtime==3?1:0);
}

static inline int item_show(const ScrollbackLine*x,int ma) {
  static char b[0x8000];
  static char bc[0x8000];
  char*d=scrollback+x->offset;
  uint32_t k;
  int i;
  int n=0;
  int s=0;
  int sc=COLOR_COMMAND;
  int cx=0;
  int cy=0;
  if((x->kind&SCRBACK_EXCLUDE) || !x->length) return 0;
  if(showitemtime==ITEMTIME_DAYGROUP && (x->kind&SCRBACK_DAYGROUP)) {
    printf("\e[0;%sm[%4.4s-%2.2s-%2.2s]\e[1E",colors[COLOR_DATE],x->date,x->date+4,x->date+6);
    if(++cy==ma) return cy;
  }
  switch(showitemtime) {
    case ITEMTIME_DATETIME: cx+=6,printf("\e[0;%sm%2.2s-%2.2s ",colors[COLOR_DATE],x->date+4,x->date+6);
    default: cx+=8,printf("\e[0;%sm%2.2s:%2.2s:%2.2s",colors[COLOR_TIME],x->date+8,x->date+10,x->date+12);
    if(!(x->kind&SCRBACK_MARKED)) cx++,printf("\e[0;%sm ",colors[COLOR_NORMAL]);
    case ITEMTIME_NONE: if(x->kind&SCRBACK_MARKED) cx++,printf("\e[0;%sm\e(0n\e(B",colors[COLOR_MARKED]);
  }
  if(x->kind&SCRBACK_REMOTE) s=4;
  if(x->kind&SCRBACK_SYSTEM) sc=COLOR_SYSTEM,s=-1;
  if(x->command&COMMAND_TAB) b[n]=0x00,bc[n]=COLOR_ENTRY_PREFIX,sc=COLOR_TAB_COMMAND,++n,s=2;
  if(x->command&COMMAND_SLASH) b[n]='/',bc[n]=COLOR_ENTRY_PREFIX,sc=COLOR_SLASH_COMMAND,++n,s=2;
  if(x->command&COMMAND_BANG) b[n]='!',bc[n]=COLOR_ENTRY_PREFIX,sc=COLOR_TEXT,++n,s=1;
  if(!(x->kind&0x4B)) b[n]='>',bc[n]=COLOR_OWN_PREFIX,sc=COLOR_COMMAND,++n,s=4;
  if(s==4 && *d==':') sc=COLOR_NAME,s=3;
  for(k=0;k<x->length && n<0x8000;k++) {
    b[n]=i=d[k]; bc[n]=sc;
    if(i&~0x7F) b[n]='$',bc[n]=COLOR_CONTROL_CHAR;
    else if(i==0x7F) b[n]='?',bc[n]=COLOR_CONTROL_CHAR;
    else if(i<0x20) b[n]+='@',bc[n]=COLOR_CONTROL_CHAR;
    switch(s) {
      case 0: if(i==':') bc[n]=COLOR_COLON,sc=COLOR_TEXT,s=1; else if(i!=' ') s=2; break;
      case 1: if(!i) s=2; break;
      case 2: if(i==' ') bc[n]=COLOR_NORMAL,sc=COLOR_TEXT,s=0; break;
      case 3: if(i==' ') bc[n]=COLOR_NORMAL,sc=COLOR_COMMAND,s=4; break;
      case 4: if(i==' ') bc[n]=COLOR_NORMAL,sc=COLOR_TEXT; else if(i==':') bc[n]=COLOR_COLON,s=-1; else s=5; break;
      case 5: if(i==' ') bc[n]=COLOR_NORMAL,sc=COLOR_TEXT,s=4; break;
    }
    if((x->kind&SCRBACK_PASSWORD) && bc[n]==COLOR_TEXT) bc[n]=COLOR_PASSWORD;
    ++n;
  }
  sc=-1;
  for(i=0;i<n;i++) {
    if(cx>=ttycols) {
      if(++cy==ma) return cy;
      printf("\e[0;%sm\e[1E\e(0x\e(B",colors[sc=COLOR_WRAP]);
      cx=1;
    }
    if(sc!=bc[i]) printf("\e[0;%sm",colors[sc=bc[i]]);
    if(b[i]>=0x20) putchar(b[i]); else printf("\e(0%c\e(B",b[i]+0x60);
    cx++;
  }
  return cy+(cx?1:0);
}

static void redraw_top(void) {
  uint32_t y=viewline;
  int u=midrow+viewline1;
  top_changed=0;
  printf("\e[%d;%dH\e[0;%sm\e[1J\e[?7l",midrow,ttycols,colors[COLOR_BACKGROUND]);
  if(!scrollback || !u) return;
  while(u>0) {
    u-=item_rows(scrolllines+y);
    if(y==firstline || u<=0) break;
    y=y?(y-1):nscrolllines-1;
  }
  while(u<midrow) {
    printf("\e[%d;1H",(u>0?u:0)+1);
    u+=item_show(scrolllines+y,midrow-u);
    if(y++==lastline) break;
    if(y==nscrolllines) y=0;
  }
  printf("\e[?7h");
}

static int mid_field(char id,char*f,int m) {
  int n;
  switch(id) {
    case 'E':
      for(n=0;n<iesclen;n++) f[n]=(iesc[n]&0xFF)<=0x20?(iesc[n]|0x40):(iesc[n]&0xFF)>=0x7F?'?':iesc[n];
      f[iesclen]=0;
      break;
    case 'H': if(bio) snprintf(f,256,"%s:%s",r_host,r_port); break;
    case 'c': snprintf(f,256,"%d",ttycols); break;
    case 'h': if(bio) strcpy(f,r_host); break;
    case 'n': if(bio) strcpy(f,r_port); break;
    case 'r': snprintf(f,256,"%d",ttyrows); break;
    case 'u': snprintf(f,256,"%s",userstatus); break;
    case 'y': snprintf(f,256,"%d",-((lasthist-curhist+nhistory)%nhistory)); break;
  }
}

static void redraw_middle(void) {
  char f[256];
  const char*y=midformat;
  int c=0;
  int n=0;
  int k=0;
  int s=1;
  int i;
  printf("\e[%d;1H\e[0;%sm\e[2K\e[?7l",midrow+1,colors[COLOR_MIDLINE]);
  while(*y) switch(i=*y++) {
    case '0' ... '9': n=10*n+i-'0'; break;
    case '#': n=ttycols>>n; break;
    case '+': k+=s*n; s=1; n=0; break;
    case '-': k+=s*n; s=-1; n=0; break;
    case '_': putchar(' '); goto endnum;
    case '|': printf("\e(0x\e(B"); break;
    case '@': k+=s*n; printf("\e[%dG",k+1); goto endnum;
    case 'A': printf("\e[0;%sm",colors[COLOR_MIDLINE_A]); break;
    case 'B': printf("\e[0;%sm",colors[COLOR_MIDLINE_B]); break;
    case 'C': putchar(bio?(connstatus?:'?'):'-'); break;
    case 'E': putchar(iesclen?(*iesc&31)+'@':'-'); break;
    case 'I': putchar(overwriting?'O':'I'); break;
    case 'L': putchar(logfile?'L':'-'); break;
    case 'R': putchar(doretry?'r':' '); break;
    case 'S': putchar(scroll_lock?(viewline==lastline?'s':'S'):'-'); break;
    case 'X': printf("\e[0;%sm",colors[COLOR_MIDLINE]); break;
    case '<': case '*': case '>':
      if(!*y) break;
      *f=0;
      k+=s*n;
      n=mid_field(*y++,f,k<255?k:255);
      if(i=='<') printf("%-*.*s",k,k,f);
      else if(i=='>') printf("%*.*s",k,k,f);
      else if(k) printf("%*s",k,f);
      else printf("%s",f);
    endnum: n=k=0; s=1;
  }
  if(showcurtime && ttycols>6) {
    time_t t=time(0);
    struct tm r={};
    localtime_r(&t,&r);
    printf("\e[%dG\e[0;%sm%02d:%02d",ttycols-4,colors[COLOR_MIDLINE_TIME],r.tm_hour,r.tm_min);
  }
  printf("\e[?7h\e[%d;%dH",midrow+2+entrycur/ttycols,entrycur%ttycols+1);
}

static void redraw_bottom(void) {
  int c=' ';
  int g=0;
  int g1=0;
  int k=(ttyrows-midrow-1)*ttycols-1;
  int q=0;
  if(entrycur>entrylen) entrycur=entrylen,putchar(0x07);
  if(entrycur>k) entrycur=k;
  if(entrycur<0) entrycur=0;
  for(k=0;;k++) {
    if(!(k%ttycols)) {
      if(k/ttycols+midrow+1==ttyrows) break;
      printf("\e[%d;1H\e[0;%sm\e[2K",midrow+2+k/ttycols,colors[COLOR_BACKGROUND]);
    }
    if(k<entrylen) {
      c=entry[k];
      if(k<entryprelen) {
        g=COLOR_ENTRY_PREFIX;
        if(c=='/') q|=16; else if(c=='!') q|=32; else if(c=='\t') {
          q|=64;
          g1=0;
          printf("\e[0;%sm\e(0`\e(B",colors[g]);
          continue;
        }
      } else switch(q) {
        case 0: g=COLOR_COMMAND; if(c==' ') q++; goto pass;
        case 1: case 17: g=COLOR_TEXT; if(c==':' && k && entry[k-1]==' ') g=COLOR_COLON,q++; break;
        case 2: g=COLOR_TEXT; break;
        case 4: g=COLOR_PASSWORD; if(c==':' && entry[k-1]==' ') g=COLOR_COLON,q++; else if(c!=' ') c='*'; break;
        case 5: g=COLOR_PASSWORD; c='*'; break;
        case 16: g=COLOR_SLASH_COMMAND; if(c==' ') q++; goto pass;
        case 18: g=COLOR_TEXT; if(!c) q=1; break;
        case 64: g=COLOR_TAB_COMMAND; if(c==' ') q=17; goto pass;
        pass: if(c==' ' && k==entryprelen+4 && !memcmp(entry+entryprelen,"PASS",4)) q=4; break;
        default: g=COLOR_NORMAL;
      }
      if(c<0x20 || c>=0x7F) {
        g=COLOR_CONTROL_CHAR;
        if(c>=0 && c<0x20) c+='@'; else if(c==0x7F) c='?'; else c='$';
      }
    } else {
      c=' '; g=COLOR_NORMAL;
    }
    if(g!=g1) printf("\e[0;%sm",colors[g1=g]);
    putchar(c);
  }
  printf("\e[%d;%dH",midrow+2+entrycur/ttycols,entrycur%ttycols+1);
}

static void redraw_screen(void) {
  struct winsize w={};
  if(window_changed) {
    window_changed=0;
    if(!ioctl(0,TIOCGWINSZ,&w)) {
      if(w.ws_col) ttycols=w.ws_col;
      if(w.ws_row) ttyrows=w.ws_row;
    }
    midrow=(maxentry+ttycols-1)/ttycols;
    if(midrow>botrows) midrow=botrows;
    midrow=ttyrows-midrow-1;
    if(midrow<0) midrow=0;
  }
  printf("\x18\e[0;%sm\e[2J",colors[COLOR_BACKGROUND]);
  redraw_top();
  redraw_middle();
  redraw_bottom();
}

static ssize_t sysecho_write(void*cookie,const char*buf,size_t size) {
  size_t z=size;
  size_t s;
  const char*p;
  while(z) {
    p=memchr(buf,'\n',z);
    s=(z<2999-sysechocur?z:2999-sysechocur);
    if(p && s>p-buf) s=p-buf;
    memcpy(sysechobuf+sysechocur,buf,s);
    sysechocur+=s;
    if(p) {
      log_send(SCRBACK_SYSTEM|(*sysechobuf=='*'?SCRBACK_LOG:0),0,sysechobuf,sysechocur);
      buf=p+1;
      z-=(s+1);
      sysechocur=0;
    } else {
      break;
    }
  }
  return size;
}

static inline void set_tty_poll(void) {
  struct epoll_event ev={.events=EPOLLIN|EPOLLRDHUP,.data.u32=EVENT_TTY};
  epoll_ctl(epollfd,EPOLL_CTL_ADD,0,&ev);
}

static void disconnect(void) {
  doretry=RETRY_NONE;
  connstatus=0;
  epoll_ctl(epollfd,EPOLL_CTL_DEL,BIO_get_fd(bio,0),0);
  BIO_free_all(bio);
  bio=0;
}

static void cancel_io(void) {
  if(doretry) fprintf(sysecho,"Canceled!\n");
  switch(doretry) {
    case RETRY_CONNECT: disconnect(); break;
    case RETRY_WRITE: writebufcur=0; break;
  }
  doretry=RETRY_NONE;
}

DefineCommand(AUTO) {
  int i,k;
  uint16_t m=automode;
  char*p;
  if(argc) {
    if(argc>1) goto bad;
    p=argv[0];
    if(*p!='-' && *p!='+' && *p!='=') {
      bad: fprintf(sysecho,"Improper use of /AUTO\n");
      return;
    }
    for(;*p;p++) {
      if(*p=='-') {
        k=0;
      } else if(*p=='+' || *p=='=') {
        k=1; if(*p=='=') m=0;
      } else {
        for(i=0;i<16;i++) if(*p==autoname[i]) break;
        if(i==16) goto bad;
        if(k) m|=1<<i; else m&=~(1<<i);
      }
    }
    automode=m;
  } else {
    fputc('=',sysecho);
    for(i=0;i<16;i++) if(m&(1<<i)) fputc(autoname[i],sysecho);
    fputc('\n',sysecho);
  }
}

DefineCommand(AUTOCH) {
  if(argc>2) {
    fprintf(sysecho,"Too many arguments\n");
  } else if(argc) {
    snprintf(autochanpre,32,"%s",argv[0]);
    snprintf(autochansep,32,"%s",argv[1]?:", ");
  } else {
    fprintf(sysecho,"Channel types: %s\nSeparators: %s\n",autochanpre,autochansep);
  }
}

DefineCommand(C) {
  struct epoll_event ev={.events=EPOLLIN|EPOLLRDHUP,.data.u32=EVENT_CLIENT};
  disconnect();
  *curchannel=0;
  snprintf(r_host,256,"%s",argc?argv[0]:"127.0.0.1");
  snprintf(r_port,16,"%s",argc>1?argv[1]:"194");
  bio=BIO_new_connect(r_host);
  if(!bio) {
    fprintf(sysecho,"Cannot allocate BIO\n");
    return;
  }
  BIO_set_conn_port(bio,r_port);
  BIO_set_nbio(bio,1);
  if(BIO_do_connect(bio)==1) {
    epoll_ctl(epollfd,EPOLL_CTL_ADD,BIO_get_fd(bio,0),&ev);
    fprintf(sysecho,"* Connected to %s:%s\n",r_host,r_port);
    connstatus='C';
  } else if(BIO_should_retry(bio)) {
    ev.events=EPOLLOUT|EPOLLONESHOT;
    epoll_ctl(epollfd,EPOLL_CTL_ADD,BIO_get_fd(bio,0),&ev);
    fprintf(sysecho,"* Trying to connect to %s:%s ...\n",r_host,r_port);
    connstatus='c';
    doretry=RETRY_CONNECT;
  } else {
    fprintf(sysecho,"* Cannot connect to %s:%s\n",r_host,r_port);
    disconnect();
  }
}

DefineCommand(CD) {
  if(argc && chdir(argv[0])) fprintf(sysecho,"%m\n");
}

DefineCommand(CH) {
  if(argc) snprintf(curchannel,256,"%s",argv[0]); else fprintf(sysecho,"%s\n",curchannel);
}

DefineCommand(CLS) {
  if(scrolllines) scrolllines->length=0;
  firstline=lastline=0;
}

DefineCommand(COARSETIME) {
  if(argc && argv[0][0]) {
    if(argv[0][0]=='0') clockid=CLOCK_REALTIME;
    if(argv[0][0]=='1') clockid=CLOCK_REALTIME_COARSE;
  } else {
    fprintf(sysecho,"%c\n",clockid==CLOCK_REALTIME_COARSE?'1':'0');
  }
}

DefineCommand(COLOR) {
  char*p;
  int n;
  if(argc) {
    n=strtol(argv[0],0,10);
    if(n<0 || n>=NCOLORS) {
      fprintf(sysecho,"Invalid usage code %d\n",n);
      return;
    }
  }
  if(argc==1) {
    fprintf(sysecho,"%s\n",colors[n]);
  } else if(argc==2) {
    for(p=argv[1];*p;p++) if(*p!=';' && (*p<'0' || *p>'9')) {
      fprintf(sysecho,"Improper SGR format\n");
      return;
    }
    if(colors_alloc[n>>3]&(1<<(n&7))) free(colors[n]);
    colors[n]=strdup(argv[1]);
    if(!colors[n]) err(1,"Allocation failed");
  } else {
    fprintf(sysecho,"Wrong number of arguments\n");
  }
}

DefineCommand(CS) {
  //TODO: implement secure connection
}

DefineCommand(CU) {
  //TODO: implement UNIX domain socket connection
}

DefineCommand(DIS) {
  disconnect();
}

DefineCommand(ECHO) {
  int i;
  for(i=0;i<argc;i++) fprintf(sysecho,"%s\n",argv[i]);
}

DefineCommand(ENFORCE) {
  if(argc && fopen(argv[0],"r")) {
    puts("\e[2J\e[m/ENFORCE failed!!!");
    fflush(stdout);
    read(0,inbuf,1);
    exit(1);
  }
}

DefineCommand(F) {
  char*p;
  FilterInfo*f;
  int i,j;
  uint32_t u;
  PCRE2_SIZE er;
  // /F name flags regexp act_type act_value
  if(!argc) {
    for(i=0;i<nfilters;i++) {
      fprintf(sysecho,"%s %c",filters[i].name,filters[i].flag&FILTER_ENABLE?'+':'-');
      if(filters[i].flag&FILTER_INVERT) fputc('I',sysecho);
      if(filters[i].flag&FILTER_MACRO) fputc('M',sysecho);
      if(filters[i].flag&FILTER_REMOTE) fputc('R',sysecho);
      if(filters[i].flag&FILTER_INPUT) fputc('S',sysecho);
      if(filters[i].flag&FILTER_ALTVIEW) fputc('V',sysecho);
      if(filters[i].group) fprintf(sysecho,"%d",filters[i].group);
      fputc('\n',sysecho);
    }
  } else if(argc==2 && argv[1][0] && !argv[1][1]) {
    f=find_filter(argv[0]);
    if(!f) {
      notfound:
      if(argc!=2 || argv[1][0]=='+') fprintf(sysecho,"Not found\n");
      return;
    }
    switch(argv[1][0]) {
      case '-': f->flag&=~FILTER_ENABLE; break;
      case '+': f->flag|=FILTER_ENABLE; break;
      case '!':
        delete:
        pcre2_code_free(f->patt);
        switch(f->act) {
          case ACT_REPLACE: case ACT_REPLACEG:
          case ACT_EXEC: case ACT_EXECG:
          case ACT_USTATUS:
            free(f->ext.sub); break;
        }
        --nfilters;
        if(f==filters && !nfilters) {
          free(filters);
          filters=0;
          if(novec==1) return;
          pcre2_match_data_free(matchdata);
          matchdata=pcre2_match_data_create(1,0);
          if(!matchdata) err(1,"Allocation failed");
          novec=1;
        } else {
          i=f-filters;
          memmove(f,f+1,(nfilters-i)*sizeof(FilterInfo));
        }
        break;
      default: fprintf(sysecho,"Improper use of /F\n");
    }
  } else if(argc==3 || argc==5) {
    if(find_filter(argv[0])) {
      fprintf(sysecho,"Filter is already defined\n");
      return;
    }
    filters=realloc(filters,(nfilters+1)*sizeof(FilterInfo));
    p=argv[0]+strcspn(argv[0],"<>");
    if(*p=='>' && p[1]=='>') {
      f=filters+nfilters;
    } else if(*p=='<' && p[1]=='<') {
      f=filters;
      memmove(f+1,f,nfilters*sizeof(FilterInfo));
    } else if(*p=='>' || *p=='<') {
      f=find_filter(p+1);
      if(!f) goto notfound;
      if(*p=='>') f++;
      i=f-filters;
      if(i<nfilters) memmove(f+1,f,(nfilters-i)*sizeof(FilterInfo));
    } else if(p=strchr(p,'#')) {
      for(i=nfilters-1;i>=0;i--) if(!memcmp(filters[i].name,argv[0],p+1-argv[0])) break;
      if(i<0) goto notfound;
      f=filters+(++i);
      if(i<nfilters) memmove(f+1,f,(nfilters-i)*sizeof(FilterInfo));
    } else {
      f=filters+nfilters;
    }
    ++nfilters;
    *f=(FilterInfo){};
    snprintf(f->name,8,"%s",argv[0]);
    *strchrnul(f->name,'<')=*strchrnul(f->name,'>')=0;
    j=0;
    f->flag=FILTER_ENABLE;
    for(p=argv[1];*p;p++) switch(*p) {
      case 'D': case 'd': f->flag&=~FILTER_ENABLE; break;
      case 'I': case 'i': f->flag^=FILTER_INVERT; break;
      case 'J': case 'j': j|=1; break;
      case 'M': case 'm': f->flag|=FILTER_MACRO; break;
      case 'Q': case 'q': j|=2; break;
      case 'R': case 'r': f->flag|=FILTER_REMOTE; break;
      case 'S': case 's': f->flag|=FILTER_INPUT; break;
      case 'U': case 'u': j|=4; break;
      case 'V': case 'v': f->flag|=FILTER_ALTVIEW; break;
      case '0' ... '9': f->group=10*f->group+*p-'0'; break;
      default: fprintf(sysecho,"Improper flag: %c\n",*p); goto delete;
    }
    f->patt=pcre2_compile((void*)argv[2],PCRE2_ZERO_TERMINATED,
     PCRE2_ALLOW_EMPTY_CLASS|PCRE2_ALT_VERBNAMES|PCRE2_DOLLAR_ENDONLY|PCRE2_DOTALL|PCRE2_DUPNAMES|PCRE2_NEVER_UCP|PCRE2_NEVER_UTF
     |(j&2?PCRE2_NO_START_OPTIMIZE:0)|(j&4?PCRE2_MATCH_UNSET_BACKREF:0) ,&i,&er,0);
    if(!f->patt) {
      PCRE2_UCHAR b[256];
      if(pcre2_get_error_message(i,b,255)<1) strcpy(b,"???");
      fprintf(sysecho,"PCRE error (at %lu): %s\n",(unsigned long)er,(void*)b);
      goto delete;
    }
    if(pcre2_pattern_info(f->patt,PCRE2_INFO_CAPTURECOUNT,&u)) u=0;
    if(novec<=u) {
      novec=u+1;
      pcre2_match_data_free(matchdata);
      matchdata=pcre2_match_data_create(novec,0);
      if(!matchdata) err(1,"Allocation failed");
    }
    if(j&1) pcre2_jit_compile(f->patt,PCRE2_JIT_COMPLETE);
    //TODO: action codes
  } else {
    fprintf(sysecho,"Wrong number of arguments\n");
  }
}

DefineCommand(FAKER) {
  if(argc) log_send(SCRBACK_REMOTE,0,argv[0],strlen(argv[0]));
}

DefineCommand(FL) {
  if(logfile) fflush(logfile);
}

DefineCommand(FTEST) {
  const char*s;
  FilterInfo*f;
  int i,j;
  if(argc!=2) {
    fprintf(sysecho,"Wrong number of arguments\n");
    return;
  }
  f=find_filter(argv[0]);
  if(!f) {
    fprintf(sysecho,"Not found\n");
    return;
  }
  memset(filterresult,0,16);
  j=pcre2_match(f->patt,argv[1],PCRE2_ZERO_TERMINATED,0,0,matchdata,matchcon);
  fprintf(sysecho,"Return code: %d\nResult bits: ",j);
  for(i=0;i<128;i++) if(FilterResult(i)) fputc(i,sysecho);
  fputc('\n',sysecho);
  if(s=(const void*)pcre2_get_mark(matchdata)) fprintf(sysecho,"Mark: %s\n",s);
  if(j<0) return;
  //TODO: captured strings
}

DefineCommand(HISTORY) {
  if(argc) {
    free(history);
    lasthist=curhist=0;
    nhistory=strtol(argv[0],0,10);
    if(nhistory>0) {
      history=calloc(nhistory,sizeof(HistoryLine));
      if(!history) err(1,"Allocation failed");
    } else {
      history=0;
      nhistory=0;
    }
  } else {
    fprintf(sysecho,"%d\n",nhistory);
  }
}

DefineCommand(ITEMTIME) {
  if(argc && argv[0][0]>='0' && argv[0][0]<='3' && !argv[0][1]) showitemtime=argv[0][0]-'0';
}

static void start_log(FILE*f,int p) {
  popened_logfile=p;
  if(!(logfile=f)) {
    fprintf(sysecho,"Cannot open log file: %m\n");
  } else {
    log_time('*');
    fprintf(f,"LOGSTART %s:%s\n",bio?r_host:"",bio?r_port:"");
  }
}

static void close_log(void) {
  if(logfile) {
    log_time('*');
    fprintf(logfile,"LOGSTOP\n");
    if(popened_logfile) pclose(logfile); else fclose(logfile);
    logfile=0;
  }
}

DefineCommand(LOG) {
  close_log();
  if(argc && argv[0][0]) start_log(fopen(argv[0],"a"),0);
}

DefineCommand(LOGPIPE) {
  close_log();
  if(argc && argv[0][0]) start_log(popen(argv[0],"w"),0);
}

DefineCommand(MAXENTRY) {
  if(argc) {
    if(oldentry) return;
    maxentry=strtol(argv[0],0,10);
    if(maxentry<32) maxentry=maxentry?32:1024;
    if(maxentry>32000) maxentry=32000;
    oldentry=entry;
    entry=calloc(1,maxentry+1);
    if(!entry) err(1,"Allocation failed");
    entrycur=entrylen=entryprelen=*entry=0;
    if(argc>1) {
      botrows=strtol(argv[1],0,10)?:2;
      window_changed=1;
    }
  } else {
    fprintf(sysecho,"%d\n",maxentry);
  }
}

DefineCommand(MIDFORMAT) {
  if(argc) {
    snprintf(midformat,512,"%s",argv[0]);
  } else {
    fprintf(sysecho,"%s\n",midformat);
  }
}

DefineCommand(MIDTIME) {
  if(argc && (argv[0][0]&0xFE)==0x30) showcurtime=argv[0][0]&1;
}

DefineCommand(Q) {
  exit(argc?strtol(argv[0],0,0):0);
}

DefineCommand(RAWTTY) {
  if(argc) fputs(argv[0],stdout);
}

DefineCommand(RLIMIT) {
  struct rlimit x={};
  int r;
  if(!argc) return;
  switch(argv[0][0]) {
    case 'A': case 'a': r=RLIMIT_AS; break;
    case 'D': case 'd': r=RLIMIT_DATA; break;
    case 'F': case 'f': r=RLIMIT_FSIZE; break;
    case 'O': case 'o': r=RLIMIT_NOFILE; break;
    case 'S': case 's': r=RLIMIT_STACK; break;
    default: fprintf(sysecho,"Improper /RLIMIT\n"); return;
  }
  if(argc==1) {
    if(getrlimit(r,&x)) { fprintf(sysecho,"%m\n"); return; }
    fprintf(sysecho,"%llu %llu\n",(unsigned long long)x.rlim_cur,(unsigned long long)x.rlim_max);
  } else if(argc==2) {
    x.rlim_cur=x.rlim_max=strtoll(argv[1],0,10);
    if(setrlimit(r,&x)) { fprintf(sysecho,"%m\n"); return; }
  }
}

DefineCommand(SCROLLBACK) {
  uint32_t t;
  ScrollbackLine*w;
  if(argc==2) {
    scrollsize=strtoll(argv[0],0,10)?:scrollsize;
    nscrolllines=strtoll(argv[1],0,10)?:nscrolllines;
    free(scrollback);
    free(scrolllines);
    firstline=lastline=0;
    scrollback=calloc(1,scrollsize);
    scrolllines=calloc(sizeof(ScrollbackLine),nscrolllines);
    if(!scrollback || !scrolllines) err(1,"Allocation failed");
  } else if(argc==1 && argv[0][0]==31 && !argv[0][1] && logfile && scrolllines) {
    for(t=0;t<nscrolllines;t++) {
      w=scrolllines+t;
      fprintf(logfile,"(%llu) offset=%llu length=%llu kind=0x%02X command=0x%02X date=%14.14s %c%c%c\n",(unsigned long long)t
       ,(unsigned long long)w->offset,(unsigned long long)w->length,w->kind,w->command,w->date
       ,(t==firstline?'F':'-'),(t==lastline?'L':'-'),(t==viewline?'V':'-'));
    }
  } else if(!argc) {
    fprintf(sysecho,"Scrollback: %llu bytes, %llu lines\n",(unsigned long long)scrollsize,(unsigned long long)nscrolllines);
  } else {
    fprintf(sysecho,"Wrong number of arguments\n");
  }
}

DefineCommand(USTATUS) {
  if(argc) snprintf(userstatus,32,"%s",argv[0]); else fprintf(sysecho,"%s\n",userstatus);
}

DefineCommand(WINCH) {
  window_changed=1;
}

static void do_read_from_server(void) {
  size_t s=0;
  char*p;
  again:
  if(readbufcur>READBUFSIZE) {
    disconnect();
    fprintf(sysecho,"* Received too long line from server\n");
    return;
  }
  if(BIO_read_ex(bio,readbuf+readbufcur,READBUFSIZE+2-readbufcur,&s)==1) {
    if(!s) return;
    if(s<0 || s>READBUFSIZE+2-readbufcur) errx(1,"Confusion");
    p=memchr(readbuf+readbufcur,'\n',s);
    readbufcur+=s;
    if(p) {
      do {
        *p=0; s=p-readbuf;
        if(s && p[-1]=='\r') p[-1]=0,s--;
        log_send(SCRBACK_REMOTE|SCRBACK_LOG,0,readbuf,s);
        memmove(readbuf,p+1,(readbuf+readbufcur)-(p+1));
        readbufcur-=((p+1)-readbuf);
      } while(p=memchr(readbuf,'\n',readbufcur));
      goto again;
    }
  }
}

static void do_write_to_server(void) {
  struct epoll_event ev={.data.u32=EVENT_CLIENT};
  size_t s;
  again:
  if(!writebufcur) {
    doretry=RETRY_NONE;
    ev.events=EPOLLIN|EPOLLRDHUP;
    epoll_ctl(epollfd,EPOLL_CTL_MOD,BIO_get_fd(bio,0),&ev);
    return;
  }
  s=0;
  if(BIO_write_ex(bio,writebuf,writebufcur,&s)==1) {
    if(s<0 || s>writebufcur) errx(1,"Confusion");
    memmove(writebuf,writebuf+s,writebufcur-=s);
    if(s) goto again;
  } else if(BIO_should_retry(bio)) {
    doretry=RETRY_WRITE;
    ev.events=EPOLLIN|EPOLLOUT|EPOLLRDHUP;
    epoll_ctl(epollfd,EPOLL_CTL_MOD,BIO_get_fd(bio,0),&ev);
  } else {
    disconnect();
    fprintf(sysecho,"* Error writing to connection\n");
  }
}

static void send_line(const char*in,size_t len) {
  if(!bio || (!len && doretry!=RETRY_WRITE)) return;
  if(writebufcur+len>WRITEBUFSIZE) {
    do_write_to_server();
    if(writebufcur+len>WRITEBUFSIZE) {
      fprintf(sysecho,"* Write buffer overflow; cannot send\n");
      return;
    }
  }
  memcpy(writebuf+writebufcur,in,len);
  writebufcur+=len;
  writebuf[writebufcur++]='\r';
  writebuf[writebufcur++]='\n';
  do_write_to_server();
}

static void do_retry_connect(void) {
  struct epoll_event ev={.events=EPOLLIN|EPOLLRDHUP,.data.u32=EVENT_CLIENT};
  socklen_t t=sizeof(int);
  int v=-1;
  // Using BIO_do_connect immediately can cause it to get stuck
  if(getsockopt(BIO_get_fd(bio,0),SOL_SOCKET,SO_ERROR,&v,&t) || v) {
    fprintf(sysecho,"* Cannot connect\n");
    disconnect();
  } else if(BIO_do_connect(bio)==1) {
    epoll_ctl(epollfd,EPOLL_CTL_MOD,BIO_get_fd(bio,0),&ev);
    fprintf(sysecho,"* Connected\n");
    connstatus='C';
  } else {
    fprintf(sysecho,"* Cannot connect.\n");
    disconnect();
  }
}

static int command_compar(const void*a,const void*b) {
  const CommandInfo*x=a;
  const CommandInfo*y=b;
  return strcmp(x->name,y->name);
}

static int macro_compar(const void*a,const void*b) {
  const MacroInfo*x=a;
  const MacroInfo*y=b;
  return strcmp(x->name,y->name);
}

static void read_config(const MacroInfo*mac,int argc,char**argv);

static void exec_command(char*line,uint32_t len,uint8_t flag) {
  char*end=line+len;
  tailcall:
  *tail_mac=0;
  if(!len) return;
  if(!(flag&COMMAND_AT)) {
    if(len>4 && !memcmp(line,"PASS ",5)) log_send(SCRBACK_PASSWORD|(flag?SCRBACK_COMMAND:0),flag,"PASS *****",10);
    else log_send(flag?SCRBACK_COMMAND:SCRBACK_LOG,flag,line,len);
  }
  if(flag&(COMMAND_SLASH|COMMAND_TAB)) {
    char*p;
    char*q;
    int argc=0;
    char*argv[64]={};
    if(*line=='#') return;
    if(p=memchr(line,' ',len)) {
      *p++=0;
      for(;;) {
        while(*p==' ') p++;
        if(p==end) break;
        if(argc==64) {
          fprintf(sysecho,"Too many arguments\n");
          return;
        }
        if(*p==':') {
          q=memchr(p,0,end-p);
          argv[argc++]=p+1;
        } else if(*p) {
          if(q=memchr(p,' ',end-p)) *q=0;
          argv[argc++]=p;
        }
        if(!q) break;
        p=q+1;
      }
    }
    if(flag&COMMAND_SLASH) {
      CommandInfo k={.name=line};
      const CommandInfo*y=0;
      if(y=bsearch(&k,commands,ncommands,sizeof(CommandInfo),command_compar)) {
        y->call(argc,argv);
      } else {
        fprintf(sysecho,"Unknown command: /%s\n",k.name);
      }
    }
    if(flag&COMMAND_TAB) {
      MacroInfo k={.name=line};
      const MacroInfo*y=0;
      if(y=bsearch(&k,macros,nmacros,sizeof(MacroInfo),macro_compar)) {
        read_config(y,argc,argv);
        if(*tail_mac) {
          line=tail_mac+1;
          memmove(tail_mac+1,tail_mac,tail_len+1);
          len=tail_len;
          flag=tail_com;
          goto tailcall;
        }
      } else {
        fprintf(sysecho,"Undefined macro: %s\n",k.name);
      }
    }
  } else if(flag&COMMAND_BANG) {
#if 0
    system(line);
#else
    fprintf(sysecho,"Not implemented\n");
#endif
  } else if(bio) {
    if((automode&AUTO_CHANNEL) && *autochanpre) {
      int k;
      char*s;
      char*e=line+len;
      if(((len>(k=8) && !memcmp(line,"PRIVMSG ",8)) || (len>(k=5) && !memcmp(line,"JOIN ",5))) && strchr(autochanpre,line[k])) {
        s=line+k+1;
        while(s<e && *s && *s!=' ' && *s!='\r' && !strchr(autochansep,*s)) s++;
        if(s==e || *s==' ') {
          e=line+k; k=s-e;
          if(k>0 && k<256) memcpy(curchannel,e,k),curchannel[k]=0;
        }
      }
    }
    send_line(line,len);
  } else {
    fprintf(sysecho,"Not connected\n");
  }
}

static void read_config(const MacroInfo*mac,int argc,char**argv) {
  uint32_t of;
  MacroInfo mi={};
  uint8_t com=0;
  char line[3000]={};
  int b=0;
  int c,i;
  char s=0;
  if(mac) {
    of=ftell(configfile);
    fseek(configfile,mac->offset,SEEK_SET);
  }
  m0: while((c=fgetc(configfile))>0) switch(c) {
    case '\t': c=' '; if(s) goto normal; break;
    case '\r': /* ignore */ break;
    case '\n':
      if(!s) break;
      line[b]=0;
      exec_command(line,b,com);
      s=0; com=0; b=0;
      break;
    case ' ': if(s) { s=2; goto normal; } break;
    case '/': if(s) goto normal; com|=COMMAND_SLASH; break;
    case '@': if(s) goto normal; com|=COMMAND_AT; break;
    case '!': if(s) goto normal; com|=COMMAND_BANG; break;
    case '#': if(!s) com|=COMMAND_SLASH; goto normal;
    case '^':
      switch(c=fgetc(configfile)) {
        case 0x40 ... 0x5F: c&=0x1F; goto normal;
        case '?': c=0x7F; goto normal;
        case '-': c='^'; goto normal;
        case '.': s=1; break;
        case ',': s=2; break;
        case '0' ... '9': case 'a' ... 'f':
          c-=(c>'9'?'a'-10:'0');
          i=fgetc(configfile);
          i-=(i>'9'?'a'-10:'0');
          c=(c<<4)+i;
          goto normal;
        case '#':
          for(i=0;curchannel[i] && b<2999;i++) line[b++]=curchannel[i];
          s=1; break;
        case '$':
          c=fgetc(configfile);
          if(c>='0' && c<='9' && b<2998 && c<argc+'0') {
            i=snprintf(line+b,2999-b,"%s",argv[c-'0']);
            if(b+i>0 && b+i<2999) b+=i;
          }
          break;
        case '%': com|=COMMAND_TAB; break;
        case '!':
          // Tail call
          if(!mac || !(com&COMMAND_TAB)) break;
          tail_com=com;
          memcpy(tail_mac,line,b);
          tail_mac[tail_len=b]=0;
          return;
      }
      break;
    case '%': if(s) goto normal; if(mac) goto end; goto m1;
    case 'a' ... 'z': if(s<2) c+='A'-'a'; goto normal;
    default: normal: if(b<2999) line[b++]=c; if(!s) s=1;
  } return;
  m1: while((c=fgetc(configfile))>0) switch(c) {
    case '\n':
      line[b]=0;
      mi.name=strdup(line);
      mi.offset=ftell(configfile);
      macros=realloc(macros,(nmacros+1)*sizeof(MacroInfo));
      if(!mi.name || !macros) err(1,"Allocation failed");
      macros[nmacros++]=mi;
      s=0; b=0;
      goto m2;
    case 'a' ... 'z': c+='A'-'a'; // fall through
    case 'A' ... 'Z': case '0' ... '9': case '-': case '_': case '.': case '+':
      if(b<2999) line[b++]=c;
  } goto end;
  m2: while((c=fgetc(configfile))>0) switch(c) {
    case '\n': s=0; break;
    case '%': if(!s) goto m1; break;
    default: if(c>0x20) s=1;
  } goto end;
  end: if(mac) fseek(configfile,of,SEEK_SET);
}

static void process_esc(void) {
  if(!iesclen) return;
  if(*iesc==0x1B) {
    if(iesc[1]!='[' && iesc[1]!='O') goto no;
    if(iesclen>3 && iesc[2]=='3' && iesc[3]=='~') {
      // Delete
      if(entrycur!=entrylen) {
        if(entrycur<entryprelen) --entryprelen;
        memmove(entry+entrycur,entry+entrycur+1,entrylen-1-entrycur);
        --entrylen;
      }
    } else if(iesclen>2 && iesc[2]=='A') {
      // Up
      if(scroll_lock) {
        if(viewline!=firstline && !viewline--) viewline=nscrolllines-1;
        viewline1=0; redraw_top();
      } else {
        entrycur-=ttycols;
        if(entrycur<0) entrycur=0;
      }
    } else if(iesclen>2 && iesc[2]=='B') {
      // Down
      if(scroll_lock) {
        if(viewline!=lastline && ++viewline==nscrolllines) viewline=0;
        viewline1=0; redraw_top();
      } else {
        entrycur+=ttycols;
        if(entrycur>entrylen) entrycur=entrylen;
      }
    } else if(iesclen>2 && iesc[2]=='C') {
      // Right
      if(entrycur<entrylen) ++entrycur;
    } else if(iesclen>2 && iesc[2]=='D') {
      // Left
      if(entrycur) --entrycur;
    } else if(iesclen>3 && iesc[2]=='1' && iesc[3]=='~') {
      // Home
      if(!scroll_lock) entrycur=entryprelen;
    } else if(iesclen>3 && iesc[2]=='4' && iesc[3]=='~') {
      // End
      if(scroll_lock) {
        viewline=lastline; viewline1=0; redraw_top();
      } else {
        entrycur=entrylen;
      }
    } else if(iesclen>3 && scroll_lock && iesc[2]=='5' && iesc[3]=='~') {
      // Page up
      if(viewline!=firstline) {
        
      }
      viewline1=0; redraw_top();
    } else if(iesclen>3 && scroll_lock && iesc[2]=='6' && iesc[3]=='~') {
      // Page down
      if(viewline!=lastline) {
        
      }
      viewline1=0; redraw_top();
    } else {
      if(iesclen>2 && iesc[iesclen-1]>'@') iesclen=0;
      return;
    }
  }
  no: iesclen=0;
}

static void process_key(uint8_t c) {
  if(iesclen==1 && *iesc==0x16 && entrycur>=entryprelen) {
    iesclen=0;
    goto literal;
  }
  switch(c) {
    case 0x03:
      iesclen=0;
      if(!*curchannel || entrycur!=entrylen) goto bell;
      entrylen+=snprintf(entry+entrylen,maxentry-entrylen,"%s",curchannel);
      if(entrylen>maxentry) entrylen=maxentry,putchar(0x07);
      entrycur=entrylen;
      break;
    case 0x07: iesclen=0; goto bell;
    case 0x08: case 0x7F:
      iesclen=0;
      if(!entrycur) break;
      if(entrycur==entryprelen) --entryprelen;
      if(entrycur==entrylen) {
        entry[entrycur]=0;
      } else {
        memmove(entry+entrycur-1,entry+entrycur,entrylen+1-entrycur);
      }
      entrycur--; entrylen--;
      break;
    case 0x09:
      iesclen=0;
      if(entrycur==entryprelen && entrycur==entrylen) goto tab;
      break;
    case 0x0C: iesclen=0; window_changed=1; break;
    case 0x0D:
      if(scroll_lock) goto unlock;
      entry[entrylen]=0;
      if((!entryprelen || (entryprelen==1 && *entry=='@')) && doretry) goto bell;
      if(entrylen) {
        int i,j,k;
        if(history && (entrylen-entryprelen<=5 || memcmp(entry+entryprelen,"PASS ",5))) {
          free(history[lasthist].data);
          if(history[lasthist].data=malloc(entrylen+1)) {
            memcpy(history[lasthist].data,entry,entrylen);
            history[lasthist].data[entrylen]=0;
            history[lasthist].prelen=entryprelen; history[lasthist].len=entrylen;
          } else {
            history[lasthist].prelen=history[lasthist].len=0;
          }
          if(++lasthist==nhistory) lasthist=0;
          curhist=lasthist;
        }
        for(i=j=0;i<entryprelen;i++) j|=(entry[i]=='/'?COMMAND_SLASH:entry[i]=='@'?COMMAND_AT:entry[i]=='!'?COMMAND_BANG:entry[i]=='\t'?COMMAND_TAB:0);
        i=entryprelen; k=entrylen;
        entrycur=entrylen=entryprelen=0;
        exec_command(entry+i,k-i,j);
      }
      break;
    case 0x0E: c=1; goto history;
    case 0x10: c=nhistory-1; history:
      iesclen=0;
      if(!history || curhist==(c==1?lasthist:(lasthist+1)%nhistory)) break;
      if(curhist==lasthist) {
        if(history[curhist].data=realloc(history[curhist].data,entrylen+1)) {
          memcpy(history[curhist].data,entry,entrylen);
          history[curhist].data[entrylen]=0;
          history[curhist].prelen=entryprelen; history[curhist].len=entrylen;
        }
      }
      curhist=(curhist+c)%nhistory;
      entryprelen=history[curhist].prelen;
      entrylen=history[curhist].len;
      if(entrylen>maxentry) entrylen=maxentry;
      if(history[curhist].data) memcpy(entry,history[curhist].data,entrylen);
      entrycur=entrylen;
      break;
    case 0x11: unlock: iesclen=0; scroll_lock=0; viewline=lastline; viewline1=0; redraw_top(); break;
    case 0x13: iesclen=0; scroll_lock=1; break;
    case 0x15: iesclen=0; entrycur=entrylen=entryprelen=0; break;
    case 0x16: case 0x1B: *iesc=c; iesclen=1; break;
    case 0x18: iesclen=0; cancel_io(); break;
    case 0x1A: raise(SIGTSTP); break;
    case 0x20 ... 0x7E:
      if(!iesclen) {
        if(entrycur<entryprelen) entrycur=entryprelen;
        if(entrycur==entryprelen && entrycur==entrylen && !memchr(entry,'!',entryprelen)) {
          if(c=='/' || c=='@' || c=='!') {
            tab: if(!memchr(entry,c,entryprelen)) {
              entry[entrylen++]=c;
              entryprelen++; entrycur=entrylen;
            }
            break;
          } else if(c==' ' && !memchr(entry,'/',entryprelen)) {
            if(!*curchannel) goto bell;
            entrylen+=snprintf(entry+entryprelen,maxentry-entryprelen,"PRIVMSG %s :",curchannel);
            if(entrylen>maxentry) entrylen=maxentry,putchar(0x07);
            entrycur=entrylen;
            break;
          }
        }
        if(c>='a' && c<='z' && (entrycur==entryprelen || entry[entrycur]!=':') && !memchr(entry,' ',entrycur) && !memchr(entry,'!',entryprelen)) c+='A'-'a';
        literal:
        if(entrycur==entrylen && entrycur<maxentry) {
          entry[entrycur++]=c; entrylen++;
        } else if(overwriting && entrycur<entrylen) {
          entry[entrycur++]=c;
        } else if(entrylen<maxentry) {
          memmove(entry+entrycur+1,entry+entrycur,entrylen-entrycur);
          entry[entrycur++]=c; entrylen++;
        } else {
          bell: putchar(0x07);
        }
      } else if(iesclen<8) {
        iesc[iesclen++]=c;
        process_esc();
      }
      break;
    default: iesclen=0;
  }
}

int main(int argc,char**argv) {
  int i,j;
  int fd[2];
  j=0;
  while((i=getopt(argc,argv,"+c:dn"))>0) switch(i) {
    case 'c':
      if(configfile) errx(1,"Configuration file is already specified");
      configfile=fopen(optarg,"r");
      if(!configfile) err(1,"Cannot open configuration file");
      break;
    case 'd': use_debug=1; break;
    case 'n': noconfig=1; break;
    default: return 1;
  }
  if(!noconfig && !configfile) {
    char m[256];
    char*e=getenv("HOME");
    if(!e || !*e) errx(1,"HOME environment variable is not set");
    if(snprintf(m,256,"%s%s.azircrc",e,e[strlen(e)-1]=='/'?"":"/")>255) errx(1,"Configuration file name is too long");
    configfile=fopen(m,"r");
    if(!configfile) err(1,"Cannot open configuration file");
  }
  if(pipe(fd)) err(1,"pipe");
  if(tcgetattr(0,&orig_setup_tty)) err(1,"tcgetattr");
  sigaction(SIGWINCH,&winch_act,0);
  childpid=fork();
  if(childpid==-1) err(1,"fork");
  set_tty();
  if(childpid) {
    // Parent process
    sigaction(SIGCHLD,&chld_act,0);
    close(fd[0]);
    write(fd[1],fd,1);
    close(fd[1]);
    while(pause()) {
      if(child_status==1) {
        tcsetattr(0,TCSAFLUSH,&orig_setup_tty);
        puts("\x18\e%@\e[m");
        fflush(stdout);
        raise(SIGSTOP);
        set_tty();
        kill(childpid,SIGWINCH);
        kill(childpid,SIGCONT);
      } else if(child_status==2) {
        waitpid(childpid,&j,0);
        if(WIFSIGNALED(j)) i=9;
        if(WIFEXITED(j)) i=WEXITSTATUS(j);
        break;
      } else if(child_status==3) {
        use_debug=0;
      }
    }
  } else {
    // Child process
    signal(SIGPIPE,SIG_IGN);
    prctl(PR_SET_PDEATHSIG,(long)SIGQUIT);
    epollfd=epoll_create1(EPOLL_CLOEXEC);
    if(epollfd==-1) err(1,"epoll_create");
    close(fd[1]);
    read(fd[0],fd+1,1);
    close(fd[0]);
    if(use_debug) {
      printf("\e[m\n ### PID=%lu PPID=%lu ###",(unsigned long)getpid(),(unsigned long)getppid());
      fflush(stdout);
      raise(SIGSTOP);
    }
    matchdata=pcre2_match_data_create(1,0);
    matchcon=pcre2_match_context_create(0);
    if(!matchdata || !matchcon) err(1,"Allocation failed");
    pcre2_set_callout(matchcon,filter_callout,0);
    set_tty_poll();
    sysecho=fopencookie(0,"w",(cookie_io_functions_t){.write=sysecho_write});
    if(!sysecho) err(1,"Allocation failed");
    setlinebuf(sysecho);
    if(!noconfig) {
      rewind(configfile);
      read_config(0,argc,argv);
      if(nmacros>1) qsort(macros,nmacros,sizeof(MacroInfo),macro_compar);
    }
    if(!entry) entry=calloc(1,maxentry+1);
    if(!scrollback) scrollback=calloc(1,scrollsize+1);
    if(!scrolllines) scrolllines=calloc(sizeof(ScrollbackLine),nscrolllines+1);
    if(!entry || !scrollback || !scrolllines) err(1,"Allocation failed");
    redraw_screen();
    fflush(stdout);
    while((i=epoll_wait(epollfd,&epollev,1,showcurtime?10000:-1))>=0 || errno==EINTR) {
      if(i>0) switch(epollev.data.u32) {
        case EVENT_TTY:
          j=read(0,inbuf,128);
          for(i=0;i<j;i++) process_key(inbuf[i]);
          if(!window_changed) redraw_bottom();
          break;
        case EVENT_CLIENT:
          if((epollev.events&(EPOLLOUT|EPOLLERR|EPOLLHUP)) && doretry==RETRY_CONNECT) {
            doretry=RETRY_NONE;
            do_retry_connect();
            break;
          }
          if((epollev.events&EPOLLOUT) && doretry==RETRY_WRITE) do_write_to_server();
          if(epollev.events&EPOLLIN) do_read_from_server();
          if(epollev.events&EPOLLRDHUP) {
            fprintf(sysecho,"Connection lost\n");
            disconnect();
          }
          break;
      }
      if(oldentry) {
        free(oldentry);
        oldentry=0;
      }
      if(!window_changed) {
        if(top_changed) redraw_top();
        redraw_middle();
      }
      while(window_changed) redraw_screen();
      fflush(stdout);
    }
    i=0;
  }
  signal(SIGINT,SIG_DFL);
  signal(SIGTERM,SIG_DFL);
  tcsetattr(0,TCSAFLUSH,&orig_setup_tty);
  puts("\x18\e%@\e[m\e[2J");
  return i;
}
