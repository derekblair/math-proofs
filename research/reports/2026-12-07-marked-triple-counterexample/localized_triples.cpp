#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
int D,m,N; int typ[12],lo[13],hi[13],miss[13],bud[3],inc[12]; U pr[12];
long long checked=0; unsigned long long minGood=0,minAll=0; int bestm, besttyp[12]; U bestpr[12];
long long bym[12]; 
unsigned long long countle(U *p,int n){
  unsigned long long f[1<<12]={1};
  for(U s=0;s<(1u<<n);++s) if(f[s]) for(int v=0;v<n;++v) if(!(s>>v&1)&&!(p[v]&~s)) f[s|1u<<v]+=f[s];
  return f[(1u<<n)-1];
}
void check(){
 U p[12]={}; N=m+3;
 for(int i=0;i<m;++i){
   p[i+3]=(pr[i]<<3)|hi[typ[i]];
   for(int a=0;a<3;++a) if(lo[typ[i]]>>a&1) p[a]|=1u<<(i+3);
 }
 for(int i=0;i<N;++i) for(int j=0;j<N;++j) if(p[j]>>i&1) p[j]|=p[i];
 // physical check closure and degree (independent of generation)
 for(int i=0;i<N;++i) {
   if(p[i]>>i&1) abort();
   if(i<3 && (p[i]&7)) abort();
   for(int j=0;j<N;++j) if(p[i]>>j&1 && (p[j]&~p[i])) abort();
   int d=0; for(int j=0;j<N;++j) if(i!=j && !(p[i]>>j&1) && !(p[j]>>i&1)) d++;
   if(d>D) return;
 }
 auto all=countle(p,N);
 p[1]|=1; p[2]|=3;
 auto good=countle(p,N);
 ++checked; ++bym[m];
 if(!minAll || (__int128)good*minAll<(__int128)minGood*all){
   minGood=good;minAll=all;bestm=m;
   copy(typ,typ+m,besttyp);copy(pr,pr+m,bestpr);
 }
}
void extend(int k){
 if(k==m){check();return;}
 for(int t=0;t<13;t++){
   bool ok=true;
   for(int a=0;a<3;a++) if((miss[t]>>a&1)&&bud[a]>=D-2) ok=false;
   if(!ok)continue;
   // x before new y: any anchor below x lies below y; any anchor above y lies above x.
   // mandatory x<y if some anchor lies between; mandatory y<x is impossible in this natural order.
   U allowed=0,forced=0;
   int di=__builtin_popcount((U)miss[t]);
   for(int i=0;i<k;i++){
     int x=typ[i];
     if(lo[t]&hi[x]) {ok=false;break;}
     if(!(hi[x]&~hi[t]) && !(lo[t]&~lo[x])) allowed|=1u<<i;
     if(lo[x]&hi[t]) forced|=1u<<i;
   }
   if(!ok || (forced&~allowed)) continue;
   for(U s=allowed;;s=(s-1)&allowed){
     if((s&forced)==forced){
       bool ideal=true;for(int i=0;i<k;i++)if((s>>i&1)&&(pr[i]&~s)){ideal=false;break;}
       if(ideal && di+k-__builtin_popcount(s)<=D){
         bool good=true;for(int i=0;i<k;i++) if(!(s>>i&1)&&inc[i]>=D){good=false;break;}
         if(good){
           typ[k]=t;pr[k]=s;inc[k]=di+k-__builtin_popcount(s);
           for(int a=0;a<3;a++)bud[a]+=(miss[t]>>a&1);
           for(int i=0;i<k;i++)if(!(s>>i&1))inc[i]++;
           extend(k+1);
           for(int i=0;i<k;i++)if(!(s>>i&1))inc[i]--;
           for(int a=0;a<3;a++)bud[a]-=(miss[t]>>a&1);
         }
       }
     }
     if(!s)break;
   }
 }
}
int main(int argc,char**argv){
 D=atoi(argv[1]); int k=0;
 for(int s=1;s<7;s++){lo[k]=s;miss[k]=7^s;k++;}
 for(int s=1;s<7;s++){hi[k]=s;miss[k]=7^s;k++;}
 miss[k]=7;
 for(m=0;m<=3*(D-2);m++){
   extend(0);
   cerr<<"D="<<D<<" m="<<m<<" checked="<<bym[m]<<" cumulative="<<checked<<" min="<<minGood<<"/"<<minAll<<" bestm="<<bestm<<endl;
 }
 cout<<"min "<<minGood<<"/"<<minAll<<" checked "<<checked<<" bestm "<<bestm<<"\n";
 for(int i=0;i<bestm;i++)cout<<"node "<<i<<" lo "<<lo[besttyp[i]]<<" hi "<<hi[besttyp[i]]<<" activepred "<<bestpr[i]<<"\n";
}
