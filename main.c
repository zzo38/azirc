#if 0
gcc -g -O0 -o ~/bin/azirc main.c -lssl
exit
#endif

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <err.h>
#include <errno.h>
#include <linux/prctl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <openssl/bio.h>
#include <openssl/ssl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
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
  uint32_t offset,length;
  uint8_t kind,command;
  char date[17];
} ScrollbackLine;

#define COMMAND_SLASH 0x01
#define COMMAND_AT 0x02
#define COMMAND_BANG 0x04
#define COMMAND_SEMI 0x08

#define SCRBACK_REMOTE 0x01
#define SCRBACK_SYSTEM 0x02
#define SCRBACK_MARKED 0x04
#define SCRBACK_COMMAND 0x08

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
  COLOR_SEMI_COMMAND=17,
  NCOLORS
};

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
static SSL_CTX*sslctx;
static char midformat[512];
static FILE*logfile;
static char popened_logfile=0;
static clockid_t clockid=CLOCK_REALTIME;
static char inbuf[128];
static char overwriting=0;
static uint8_t*scrollback;
static uint32_t scrollsize=1000000;
static ScrollbackLine*scrolllines;
static uint32_t nscrolllines=256;
static uint32_t firstline,lastline;
static char curchannel[256];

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
  [COLOR_SEMI_COMMAND]="40;1;37",
};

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

static void chld_act_function(int sig,siginfo_t*info,void*ucon) {
  if(info->si_code==CLD_STOPPED) child_status=1; else if(info->si_code!=CLD_CONTINUED) child_status=2;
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

static void log_time(char c) {
  struct timespec x={};
  if(logfile) {
    clock_gettime(clockid,&x);
    fprintf(logfile,"%c %lld %ld ",c,(long long)x.tv_sec,(long)x.tv_nsec);
  }
}

static void set_tty(void) {
  struct termios t={.c_iflag=IMAXBEL|BRKINT,.c_oflag=ONLCR};
  t.c_cflag=orig_setup_tty.c_cflag;
  t.c_cc[VMIN]=1;
  if(tcsetattr(0,TCSAFLUSH,&t)) err(1,"tcsetattr");
  puts("\x18\e%@\e[m\e[2J");
  fflush(stdout);
}

static void redraw_top(void) {
  
}

static void redraw_middle(void) {
  const char*y=midformat;
  printf("\e[%d;1H\e[0;%sm\e[2K",midrow+1,colors[COLOR_MIDLINE]);
  
  printf("\e[%d;%dH",midrow+2+entrycur/ttycols,entrycur%ttycols+1);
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
        if(c=='/') q|=16; else if(c=='!') q|=32; else if(c==';') q|=64;
      } else switch(q) {
        case 0: g=COLOR_COMMAND; if(c==' ') q++; break;
        case 1: case 17: g=COLOR_TEXT; if(c==':' && k && entry[k-1]==' ') g=COLOR_COLON,q++; break;
        case 2: g=COLOR_TEXT; break;
        case 16: g=COLOR_SLASH_COMMAND; if(c==' ') q++; break;
        case 18: g=COLOR_TEXT; if(!c) q=1; break;
        case 64: g=COLOR_SEMI_COMMAND; if(c==' ') q=17; break;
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
  
  return size;
}

static inline void set_tty_poll(void) {
  struct epoll_event ev={.events=EPOLLIN|EPOLLRDHUP};
  ev.data.fd=0;
  epoll_ctl(epollfd,EPOLL_CTL_ADD,0,&ev);
}

static void cmd_C(int argc,char**argv) {
  
}

static void cmd_CD(int argc,char**argv) {
  if(argc && chdir(argv[0])) fprintf(sysecho,"%m\n");
}

static void cmd_CH(int argc,char**argv) {
  if(argc) snprintf(curchannel,256,"%s",argv[0]); else fprintf(sysecho,"%s\n",curchannel);
}

static void cmd_COARSETIME(int argc,char**argv) {
  if(argc && argv[0][0]) {
    if(argv[0][0]=='0') clockid=CLOCK_REALTIME;
    if(argv[0][0]=='1') clockid=CLOCK_REALTIME_COARSE;
  } else {
    fprintf(sysecho,"%c\n",clockid==CLOCK_REALTIME_COARSE?'1':'0');
  }
}

static void cmd_COLOR(int argc,char**argv) {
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

static void cmd_CS(int argc,char**argv) {
  
}

static void cmd_ECHO(int argc,char**argv) {
  int i;
  for(i=0;i<argc;i++) fprintf(sysecho,"%s\n",argv[i]);
}

static void cmd_LOG(int argc,char**argv) {
  if(logfile) {
    log_time('*');
    fprintf(logfile,"LOGSTOP\n");
    if(popened_logfile) pclose(logfile); else fclose(logfile);
    logfile=0;
  }
  if(argc && argv[0][0]) {
    logfile=fopen(argv[0],"a");
    if(!logfile) {
      fprintf(sysecho,"Cannot open log file: %m\n");
    } else {
      log_time('*');
      fprintf(logfile,"LOGSTART\n");
    }
  }
}

static void cmd_LOGPIPE(int argc,char**argv) {
  if(logfile) {
    log_time('*');
    fprintf(logfile,"LOGSTOP\n");
    if(popened_logfile) pclose(logfile); else fclose(logfile);
    logfile=0;
  }
  if(argc && argv[0][0]) {
    logfile=popen(argv[0],"w");
    if(!logfile) {
      fprintf(sysecho,"Cannot open log file: %m\n");
    } else {
      log_time('*');
      fprintf(logfile,"LOGSTART\n");
    }
  }
}

static void cmd_MAXENTRY(int argc,char**argv) {
  if(argc) {
    if(oldentry) return;
    maxentry=strtol(argv[0],0,10);
    if(maxentry<32) maxentry=maxentry?32:1024;
    if(maxentry>32000) maxentry=32000;
    oldentry=entry;
    entry=calloc(1,maxentry+1);
    if(!entry) err(1,"Allocation failed");
    entrycur=entrylen=entryprelen=*entry=0;
  } else {
    fprintf(sysecho,"%d\n",maxentry);
  }
}

static void cmd_MIDFORMAT(int argc,char**argv) {
  if(argc) {
    snprintf(midformat,512,"%s",argv[0]);
  } else {
    fprintf(sysecho,"%s\n",midformat);
  }
}

static void cmd_Q(int argc,char**argv) {
  exit(argc?strtol(argv[0],0,0):0);
}

static void cmd_RAWTTY(int argc,char**argv) {
  if(argc) fputs(argv[0],stdout);
}

static void cmd_WINCH(int argc,char**argv) {
  window_changed=1;
}

static int command_compar(const void*a,const void*b) {
  const CommandInfo*x=a;
  const CommandInfo*y=b;
  return strcmp(x->name,y->name);
}

static void exec_command(char*line,uint32_t len,uint8_t flag) {
  char*end=line+len;
  if(!len) return;
  if(!(flag&COMMAND_AT)) {
    
  }
  if(flag&COMMAND_BANG) {
    system(line);
  } else if(flag&COMMAND_SLASH) {
    CommandInfo k={.name=line};
    const CommandInfo*y=0;
    char*p;
    char*q;
    int argc=0;
    char*argv[64]={};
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
    if(y=bsearch(&k,commands,ncommands,sizeof(CommandInfo),command_compar)) {
      y->call(argc,argv);
    } else {
      fprintf(sysecho,"Unknown command: /%s\n",k.name);
    }
  } else if(bio) {
    
  } else {
    fprintf(sysecho,"Not connected\n");
  }
}

static void load_config(void) {
  char line[3000]={};
  int c;
  rewind(configfile);
  
}

static void process_esc(void) {
  if(!iesclen) return;
  if(*iesc==0x1B) {
    if(iesc[1]!='[') goto no;
    if(iesclen>3 && iesc[2]=='3' && iesc[3]=='~') {
      // Delete
      if(entrycur!=entrylen) {
        if(entrycur<entryprelen) --entryprelen;
        memmove(entry+entrycur,entry+entrycur+1,entrylen-1-entrycur);
        --entrylen;
      }
    } else if(iesclen>2 && iesc[2]=='A') {
      // Up
      entrycur-=ttycols;
      if(entrycur<0) entrycur=0;
    } else if(iesclen>2 && iesc[2]=='B') {
      // Down
      entrycur+=ttycols;
      if(entrycur>entrylen) entrycur=entrylen;
    } else if(iesclen>2 && iesc[2]=='C') {
      // Right
      if(entrycur<entrylen) ++entrycur;
    } else if(iesclen>2 && iesc[2]=='D') {
      // Left
      if(entrycur) --entrycur;
    } else if(iesclen>3 && iesc[2]=='1' && iesc[3]=='~') {
      // Home
      entrycur=entryprelen;
    } else if(iesclen>3 && iesc[2]=='2' && iesc[3]=='~') {
      // End
      entrycur=entrylen;
    } else {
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
    case 0x0C: iesclen=0; window_changed=1; break;
    case 0x0D:
      entry[entrylen]=0;
      if(entrylen) {
        int i,j,k;
        for(i=j=0;i<entryprelen;i++) j|=(entry[i]=='/'?COMMAND_SLASH:entry[i]=='@'?COMMAND_AT:entry[i]=='!'?COMMAND_BANG:entry[i]==';'?COMMAND_SEMI:0);
        i=entryprelen; k=entrylen;
        entrycur=entrylen=entryprelen=0;
        exec_command(entry+i,k-i,j);
      }
      break;
    case 0x16: case 0x1B: *iesc=c; iesclen=1; break;
    case 0x1A: raise(SIGSTOP); break;
    case 0x20 ... 0x7E:
      if(!iesclen) {
        if(entrycur<entryprelen) entrycur=entryprelen;
        if(entrycur==entryprelen && entrycur==entrylen && !memchr(entry,'!',entryprelen)) {
          if(c=='/' || c=='@' || c=='!' || c==';') {
            if(!memchr(entry,c,entryprelen)) {
              entry[entrylen++]=c;
              entryprelen++; entrycur=entrylen;
            }
            break;
          } else if(c==' ' && !memchr(entry,'/',entryprelen)) {
            if(!bio || !*curchannel) goto bell;
            entrylen+=snprintf(entry+entryprelen,maxentry-entryprelen,"PRIVMSG %s :",curchannel);
            if(entrylen>maxentry) entrylen=maxentry,putchar(0x07);
            entrycur=entrylen;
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
          entry[entrycur++]=c;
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
  while((i=getopt(argc,argv,"+c:n"))>0) switch(i) {
    case 'c':
      if(configfile) errx(1,"Configuration file is already specified");
      configfile=fopen(optarg,"r");
      if(!configfile) err(1,"Cannot open configuration file");
      break;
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
    set_tty_poll();
    if(!noconfig) load_config();
    entry=calloc(1,maxentry+1);
    scrollback=calloc(1,scrollsize+1);
    scrolllines=calloc(sizeof(ScrollbackLine),nscrolllines+1);
    if(!entry || !scrollback || !nscrolllines) err(1,"Allocation failed");
    sysecho=fopencookie(0,"w",(cookie_io_functions_t){.write=sysecho_write});
    if(!sysecho) err(1,"Allocation failed");
    redraw_screen();
    fflush(stdout);
    while((i=epoll_wait(epollfd,&epollev,1,showcurtime?10000:-1))>=0 || errno==EINTR) {
      if(i>0) switch(epollev.data.fd) {
        case 0:
          j=read(0,inbuf,128);
          for(i=0;i<j;i++) process_key(inbuf[i]);
          if(!window_changed) redraw_bottom();
          break;
      }
      if(oldentry) {
        free(oldentry);
        oldentry=0;
      }
      if(!window_changed) redraw_middle();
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
