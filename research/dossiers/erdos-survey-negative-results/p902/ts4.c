// [HP] min-conflicts tabu search for a tournament with Schutte property S4 (every 4-set has a common dominator)
// usage: ts4 n init(0=random,1=QR67 minus vertices) seed secs outprefix
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef unsigned __int128 u128;
int n; u128 in_[128]; // in_[x] bit y set iff y->x
static inline int arc(int y,int x){return (in_[x]>>y)&1;} // y->x ?
static inline int pc(u128 v){return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64));}
long count_bad(){ long b=0; for(int a=0;a<n;a++)for(int c=a+1;c<n;c++){u128 ac=in_[a]&in_[c]; if(!ac){b+=(long)(n-c-1)*(n-c-2)/2;continue;}
  for(int d=c+1;d<n;d++){u128 acd=ac&in_[d]; if(!acd){b+=n-d-1;continue;} for(int e=d+1;e<n;e++) if(!(acd&in_[e])) b++;}} return b;}
// count bad 4-sets containing vertex v (with current in_)
long bad_with(int v,int skip){ long b=0; int o[128],m=0; for(int i=0;i<n;i++) if(i!=v&&i!=skip) o[m++]=i;
  for(int i=0;i<m;i++){u128 s1=in_[v]&in_[o[i]]; for(int j=i+1;j<m;j++){u128 s2=s1&in_[o[j]]; for(int k=j+1;k<m;k++) if(!(s2&in_[o[k]])) b++;}} return b;}
long bad_both(int x,int y){ long b=0; u128 s=in_[x]&in_[y]; for(int i=0;i<n;i++){ if(i==x||i==y) continue; u128 s2=s&in_[i]; for(int j=i+1;j<n;j++){ if(j==x||j==y) continue; if(!(s2&in_[j])) b++;}} return b;}
long local(int x,int y){ return bad_with(x,y)+bad_with(y,x)+bad_both(x,y);} // bad sets containing x or y
void flip(int x,int y){ // reverse arc between x,y
  if(arc(x,y)){ in_[y]&=~((u128)1<<x); in_[x]|=((u128)1<<y);} else { in_[x]&=~((u128)1<<y); in_[y]|=((u128)1<<x);} }
int main(int argc,char**argv){
  n=atoi(argv[1]); int init=atoi(argv[2]); srand(atoi(argv[3])); double secs=atof(argv[4]); char*pre=argv[5];
  memset(in_,0,sizeof in_);
  if(init==1){ int p=67, qr[67]={0}; for(int i=1;i<p;i++) qr[(i*i)%p]=1; // vertices 0..n-1 of QR67
    for(int x=0;x<n;x++)for(int y=0;y<n;y++) if(x!=y && qr[((y-x)%p+p)%p]) in_[x]|=(u128)1<<y; // y->x iff y-x in QR
  } else { for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){ if(rand()&1) in_[y]|=(u128)1<<x; else in_[x]|=(u128)1<<y; } }
  long cur=count_bad(), best=cur; printf("n=%d init=%d start bad=%ld\n",n,init,cur); fflush(stdout);
  static int tabu[128][128]; memset(tabu,0,sizeof tabu); long it=0; time_t t0=time(0);
  while(cur>0 && difftime(time(0),t0)<secs){
    it++;
    // pick a random bad 4-set by sampling
    int A[4]; for(;;){ for(int i=0;i<4;i++){ again: A[i]=rand()%n; for(int j=0;j<i;j++) if(A[j]==A[i]) goto again; }
      if(!(in_[A[0]]&in_[A[1]]&in_[A[2]]&in_[A[3]])) break; }
    // candidate flips: for z not in A with exactly one a->z arc (i.e. z beats 3 of 4), flip (a,z)
    int bx=-1,by=-1; long bd=1L<<60; int ncand=0;
    for(int z=0;z<n;z++){ if(z==A[0]||z==A[1]||z==A[2]||z==A[3]) continue; int miss=-1,cnt=0;
      for(int i=0;i<4;i++) if(!arc(z,A[i])){cnt++;miss=A[i];}
      if(cnt!=1) continue; int x=miss,y=z;
      if(tabu[x][y]>it && rand()%20) continue;
      long before=local(x,y); flip(x,y); long after=local(x,y); flip(x,y);
      long dl=after-before; ncand++;
      if(dl<bd || (dl==bd && rand()%2)){bd=dl;bx=x;by=y;}
    }
    if(bx<0) continue;
    flip(bx,by); cur+=bd; tabu[bx][by]=tabu[by][bx]=it+10+rand()%10;
    if(cur<best){best=cur; printf("it=%ld bad=%ld t=%.0f\n",it,cur,difftime(time(0),t0)); fflush(stdout);}
    if(it%2000==0){ long chk=count_bad(); if(chk!=cur){printf("DRIFT %ld vs %ld\n",chk,cur); cur=chk;} }
  }
  long fin=count_bad(); printf("END it=%ld bad=%ld best=%ld\n",it,fin,best);
  if(fin==0){ char fn[256]; sprintf(fn,"%s_n%d.txt",pre,n); FILE*f=fopen(fn,"w"); for(int x=0;x<n;x++)for(int y=0;y<n;y++) if(x!=y&&arc(x,y)) fprintf(f,"%d %d\n",x,y); fclose(f); printf("FOUND wrote %s\n",fn);}
  return 0; }
