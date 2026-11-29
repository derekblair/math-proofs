#include <bits/stdc++.h>
using namespace std;
constexpr int t=6, TM=(1<<t)-1, MAXN=14;
using I=uint64_t;
int n,d,u,h,ext, D0=t,N0=t,U0=t;
vector<int> omit;
I profileCases=0,templates=0,skippedTwin=0,checked=0,unbalanced=0,nextProgress=0,skippedGraph=0,skippedOne=0;
array<int,MAXN> p,stamp,fstamp,gstamp;
array<I,1<<MAXN> f,b;
array<int,1<<MAXN> sts,fsts;
array<I,15> oo,besto,score;
I bestDen=1,bestNum=1;
int epoch=0,full=0;
const int setMask=(1<<t)-1;
vector<pair<int,int>> ap, opts, pp;
vector<int> live;
I dfs(int m){
 if(m==full)return 1;
 if(sts[m]==epoch)return b[m];
 sts[m]=epoch;
 I cnt=0;int rem=full^m;
 for(int q=rem;q;q&=q-1){int v=__builtin_ctz(q);if((p[v]&rem)==0)cnt+=dfs(m|1<<v);}
 live.push_back(m);return b[m]=cnt;
}
bool evaluate(){
 templates++;
 ++epoch; live.clear();
 I total=dfs(0);
 score.fill(0);fsts[0]=epoch;f[0]=1;
 for(auto it=live.rbegin();it!=live.rend();it++){
  int m=*it, rem=full^m;
  if(fsts[m]!=epoch)throw runtime_error("topological");
  for(int q=rem;q;q&=q-1){
   int v=__builtin_ctz(q);if(p[v]&rem)continue;
   int y=m|1<<v;
   if(fsts[y]!=epoch){fsts[y]=epoch;f[y]=0;}
   f[y]+=f[m];
   if(v<t){
    I e=f[m]*(y==full?1:b[y]);
    for(int z=0;z<15;z++)if(pp[z].second==v&&(m>>pp[z].first&1))score[z]+=e;
   }
  }
 }
 if(f[full]!=total||fsts[full]!=epoch)throw runtime_error("flow");
 I best=0;for(I c:score)best=max(best,min(c,total-c));
 if((__uint128_t)best*bestDen<(__uint128_t)bestNum*total){
  bestNum=best;bestDen=total;besto=score;
  cout<<"best N="<<n<<" D="<<d<<" U="<<u<<" C="<<best<<"/"<<total<<" p";
  for(int i=0;i<n;i++)cout<<" "<<p[i];cout<<" counts";for(I c:score)cout<<" "<<c;cout<<endl;
 }
 checked++;
 if(3*best<=total){unbalanced++;return true;}
 return false;
}
bool edges(int i){
 if(i==(int)opts.size())return evaluate();
 auto [x,y]=opts[i];
 bool forced=false;
 for(int a=x+1;a<y;a++) if((p[y]>>a&1)&&(p[a]>>x&1)){forced=true;break;}
 if(!forced&&edges(i+1))return true;
 p[y]|=1<<x;
 bool a=edges(i+1);p[y]^=1<<x;return a;
}
bool assigned(){
 profileCases++;
 int labels[t]={};
 for(int v=0;v<ext;v++)for(int j=0;j<t;j++)if(omit[v]>>j&1)labels[j]|=1<<v;
 for(auto [i,j]:pp)if(labels[i]==labels[j]){skippedTwin++;return false;}
 int missD=0,missU=0;vector<int> edD,edU;
 for(int z=D0;z<N0;z++){missD|=omit[z-t];if(__builtin_popcount(omit[z-t])==2)edD.push_back(omit[z-t]);}
 for(int z=U0;z<n;z++){missU|=omit[z-t];if(__builtin_popcount(omit[z-t])==2)edU.push_back(omit[z-t]);}
 for(int m=1;m<=TM;m++){
  int k=__builtin_popcount(m);
  if((k==3||k==4||k==5) && m&missD && m&missU && k!=4)continue;
  bool l=true,r=true;
  for(int e:edD)l&=(e&m)!=e;
  for(int e:edU)r&=(e&m)!=e;
  if(k==4&&l&&r){skippedGraph++;return false;}
  if((k==3&& (!(m&missD)&&r || !(m&missU)&&l))||(k==5&&(!(m&missD)||!(m&missU)))){skippedOne++;return false;}
 }
 p.fill(0);opts.clear();
 for(int x=D0;x<N0;x++){
  for(int y=0;y<t;y++)if(!(omit[x-t]>>y&1))p[y]|=1<<x;
  for(int y=U0;y<n;y++)p[y]|=1<<x;
  for(int y=x+1;y<N0;y++)if((omit[x-t]&~omit[y-t])==0)opts.push_back({x,y});
  for(int y=N0;y<U0;y++)opts.push_back({x,y});
 }
 for(int x=N0;x<U0;x++)for(int y=x+1;y<n;y++)opts.push_back({x,y});
 for(int y=U0;y<n;y++){
  for(int x=0;x<t;x++)if(!(omit[y-t]>>x&1))p[y]|=1<<x;
  for(int x=U0;x<y;x++)if((omit[y-t]&~omit[x-t])==0)opts.push_back({x,y});
 }
 sort(opts.begin(),opts.end(),[](auto a,auto b){return (a.second-a.first)<(b.second-b.first);});return edges(0);
}
vector<int> chooseGroups(const vector<int>& p){
 vector<int> ms;
 for(int q=0;q<=setMask;q++){
  if(__builtin_popcount(q)>2)continue;
  bool can=true;
  for(int c:p){
   int a=c&q, b=c&~q;
   if(a&&b&&__builtin_ctz(b)<31-__builtin_clz(a)){can=false;break;}
  }
  if(can)ms.push_back(q);
 }
 return ms;
}
bool gen(int i,vector<int> cls){
 if(i==ext)return assigned();
 if(t+i>=N0&&t+i<U0){omit[i]=TM;return gen(i+1,cls);}
 for(int m:chooseGroups(cls)){
  omit[i]=m;
  vector<int> c;
  for(int x:cls){if(x&m)c.push_back(x&m);if(x&~m)c.push_back(x&~m);}
  if(gen(i+1,c))return true;
 }
 return false;
}
int main(int argc,char**argv){
 int hi=argc>1?atoi(argv[1]):11;
 for(int i=0;i<t;i++)for(int j=i+1;j<t;j++)pp.push_back({i,j});
 for(n=(argc>2?atoi(argv[2]):t+2);n<=hi;n++){
  ext=n-t; full=(1<<n)-1;omit.resize(ext);profileCases=templates=skippedTwin=checked=unbalanced=skippedGraph=skippedOne=0;
  for(d=1;d<ext;d++)for(u=1;u<=ext-d;u++){
   h=ext-d-u;N0=t+d;U0=N0+h;
   if(gen(0,{TM}))return 0;
   cout<<"progress "<<n<<" "<<d<<" "<<u<<" "<<h<<" "<<checked<<endl;
  }
  cout<<"DONE "<<n<<" profiles "<<profileCases<<" twins "<<skippedTwin<<" templates "<<templates<<" graph "<<skippedGraph<<" one "<<skippedOne<<" checked "<<checked<<endl;
 }
}
