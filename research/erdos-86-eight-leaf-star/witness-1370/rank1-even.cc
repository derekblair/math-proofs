#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct E {int y,s;};
int main(int argc,char**argv){
  int d=argc>1?atoi(argv[1]):6, runs=argc>2?atoi(argv[2]):10000;
  int n=1<<d,m=n/4; if(d!=8)return 2;
 constexpr int T=15; auto rep=[](int x){return min(x,x^T);};
 auto phase=[&](int x){if(x==rep(x))return 1; int s=0;for(int j=0;j<8;j++)if(rep(x)>>j&1)s+=__builtin_popcount(T&((1<<j)-1));return s%2?-1:1;};
  vector<int>L,R,ri(n,-1);
  for(int x=0;x<n;x++) if(x==rep(x)) if(__builtin_parity((unsigned)x)) ri[x]=R.size(),R.push_back(x); else L.push_back(x);
  vector<vector<E>> adj(m);
  for(int i=0;i<m;i++)for(int j=0;j<d;j++){
    int x=L[i],y=x^(1<<j);adj[i].push_back({ri[rep(y)],phase(y)*(__builtin_parity((unsigned)(x&((1<<j)-1)))?-1:1)});
  }
  auto score=[](int f,int z){return max(abs(f),int(z==0));};
  mt19937_64 rng(0xc1162179+unsigned(d)+(argc>3?strtoull(argv[3],nullptr,10):0));
  int best=-1; string seed; cin>>seed;
  // New maxima are a witness search only, not an exhaustion certificate.
  vector<int> s(m),h(m),z(m),best_s;
  if(seed.size()==size_t(m)){for(char c:seed) best_s.push_back(c=='+'?1:c=='-'?-1:0);}
  auto emit=[&](int run,int val){
    if(val<=best)return;best=val;if(val>=170 || best_s.empty()) best_s=s;
    cout<<d<<" "<<run<<" "<<val<<" ";
    for(int a:s)cout<<(a==1?'+':a==-1?'-':'0');
    cout<<" ";
    for(int i=0;i<m;i++)cout<<(h[i]>0?'+':h[i]<0?'-':z[i]==0?'0':'+');
    cout<<endl;
  };
  for(int run=0;run<runs;run++){
    int total=0;fill(h.begin(),h.end(),0);fill(z.begin(),z.end(),0);
    for(int i=0;i<m;i++){
      s[i]=int(rng()%3)-1;
      if(run%5==0&&s[i]==0)s[i]=1;
      if(run%4!=3&&best_s.size())s[i]=rng()%(4+4*(run%4))?best_s[i]:s[i];
      total+=s[i]==0;for(auto [y,w]:adj[i])h[y]+=w*s[i],z[y]+=s[i]==0;
    }
    for(int i=0;i<m;i++)total+=score(h[i],z[i]);
    emit(run,total);
    int steps=(40+40*(run%3))*m; double p[16][16];
    for(int k=0;k<16;k++)for(int l=0;l<16;l++)p[k][l]=exp(-l/((run%4==0?0.40:run%4==1?0.75:run%4==2?1.60:3.8)*pow(0.07,k/15.0)));
    for(int t=0;t<steps;t++){
      int r=rng()%100, ntry=r<78?1:r<95?2:3;
      int vi[3], ol[3], nw[3], delta=0;
      auto apply=[&](int i,int b){
        int old=s[i],dq=int(b==0)-int(old==0),df=b-old, t=dq;
        for(auto [y,w]:adj[i]){t+=score(h[y]+w*df,z[y]+dq)-score(h[y],z[y]); h[y]+=w*df;z[y]+=dq;}
        s[i]=b;return t;
      };
      if(ntry!=1 && run%7==0)ntry=4-ntry;
      for(int j=0;j<ntry;j++){
       int i=rng()%m;
       if(j&&rng()%3==0){int v=L[vi[0]]^(1<<(rng()%d));v^=1<<(rng()%d);i=lower_bound(L.begin(),L.end(),rep(v))-L.begin();}
       int old=s[i],b=((old+1+(rng()&1?1:2))%3)-1;
       vi[j]=i;ol[j]=old;nw[j]=b;
       delta+=apply(i,b);
      }
      int k=t*16/steps;
      if(delta>=0||(-delta<16&&(rng()>>11)*(1.0/(1ull<<53))<p[k][-delta])){
        total+=delta;emit(run,total);
      }else for(int j=ntry-1;j>=0;j--)apply(vi[j],ol[j]);
      if(best>=173)return 0;
    }
  }
}
