#include "nauty.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t Key;
static Key *keys;
static size_t len,cap;
static Key canonical(graph *g, int n) {
  int lab[10], ptn[10], orbits[10]; graph c[10];
  static DEFAULTOPTIONS_GRAPH(options);
  statsblk stats;
  options.getcanon=TRUE;
  densenauty(g,lab,ptn,orbits,&options,&stats,1,n,c);
  Key v=0; int k=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++,k++)
    if(ISELEMENT(&c[j],i))v|=UINT64_C(1)<<k;
  return v;
}
static void decode(Key v,int n,graph *g) {
  EMPTYGRAPH(g,1,n);
  int k=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++,k++)
    if(v>>k&1)ADDONEEDGE(g,i,j,1);
}
static void encode_line(Key v,int n) {
  putchar(63+n);
  int k=0,z=0;
  for(int j=0;j<n;j++)for(int i=0;i<j;i++,k++){
    z|=(v>>k&1)<<(5-k%6);
    if(k%6==5){putchar(63+z);z=0;}
  }
  if(k%6) putchar(63+z);
  putchar('\n');
}
static void append(Key v) {
  if(len==cap) {cap=cap?2*cap:256; keys=realloc(keys,cap*sizeof *keys); if(!keys)abort();}
  keys[len++]=v;
}
static int compare(const void *a,const void *b) { Key x=*(const Key*)a,y=*(const Key*)b;return (x>y)-(x<y); }
int main(int argc,char **argv) {
  nauty_check(WORDSIZE,1,10,NAUTYVERSIONID);
  if(argc==2&&!strcmp(argv[1],"canon")) {
    char s[64];
    while(fgets(s,sizeof s,stdin)){
      int n=s[0]-63;
      if(n<1||n>10||strcspn(s,"\n")!=1+(n*(n-1)/2+5)/6)return 2;
      Key x=0; int k=0; graph g[10];
      for(int j=0;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)x|=UINT64_C(1)<<k;
      decode(x,n,g); encode_line(canonical(g,n),n);
    } return 0;
  }
  append(0);
  for(int n=1;n<=10;n++) {
    if(n>=8) {
      size_t admissible=0;
      for(size_t i=0;i<len;i++){
        graph g[10];decode(keys[i],n,g);
        int good=1;
        for(int j=0;j<n;j++) if(POPCOUNT(g[j])<2){good=0;break;}
        if(good){encode_line(keys[i],n);admissible++;}
      }
      fprintf(stderr,"n=%d all_degree_max4=%zu min2=%zu\n",n,len,admissible);
    }
    if(n==10)break;
    Key *prev=keys;size_t num=len;keys=NULL;len=cap=0;
    for(size_t k=0;k<num;k++){
      graph g[10]; decode(prev[k],n,g);
      unsigned nbr[10]={0}, ok=0;
      for(int i=0;i<n;i++){
        for(int j=0;j<n;j++) if(ISELEMENT(&g[i],j))nbr[i]|=1U<<j;
        if(POPCOUNT(g[i])<4)ok|=1U<<i;
      }
      for(unsigned t=ok;;t=(t-1)&ok) {
        if(__builtin_popcount(t)<=4) {
          int good=1;
          for(int i=0;i<n;i++)if((t>>i&1)&&(t&nbr[i])){good=0;break;}
          if(good){
            graph h[10];memcpy(h,g,n*sizeof(graph));h[n]=0;
            for(int i=0;i<n;i++)if(t>>i&1)ADDONEEDGE(h,i,n,1);
            append(canonical(h,n+1));
          }
        }
        if(!t)break;
      }
    }
    free(prev);
    qsort(keys,len,sizeof *keys,compare);
    size_t u=0;
    for(size_t k=0;k<len;k++)if(!k||keys[k]!=keys[k-1])keys[u++]=keys[k];
    len=u;
  }
  free(keys);return 0;
}
