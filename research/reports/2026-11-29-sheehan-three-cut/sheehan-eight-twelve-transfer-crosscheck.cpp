#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using E=pair<int,int>;using M=vector<E>;using U=__uint128_t;
map<M,int> mi;vector<M> parts;vector<array<int,7>> spl;vector<vector<int>> cmp,by;
vector<int> sm;
#ifndef NBLUE
#define NBLUE 10
#endif
constexpr int n=NBLUE, numChords=n*(n-3)/2, nred=n-4, nedge=2*n-4;
vector<M> matching(int s){
 if(!s)return {M{}};
 int a=__builtin_ctz(s);s^=1<<a;vector<M> result;
 for(int x=s;x;x&=x-1){int b=__builtin_ctz(x);for(auto m:matching(s^(1<<b))){m.insert(m.begin(),{a,b});result.push_back(m);}}
 return result;
}
bool conn(const M&a,const M& b){
 int x=a[0].first,cur=1<<x;
 for(;;){int r=cur;for(auto &K:{cref(a),cref(b)})for(auto [u,v]:K.get())if(cur&((1<<u)|(1<<v)))r|=(1<<u)|(1<<v);if(r==cur)return __builtin_popcount(r)==2*(int)a.size();cur=r;}
}
int root(const int *P,int u){while(P[u]!=u)u=P[u];return u;}
int top(U v){auto h=(uint64_t)(v>>64);return h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)v);}
U reduce(U x,const array<U,105>& basis){while(x&&basis[top(x)])x^=basis[top(x)];return x;}
int main(){
 vector<M> MM=matching(255);map<M,int> allix;
 for(int s=1;s<256;s++)if(__builtin_popcount((unsigned)s)%2==0){
  for(auto e:matching(s)){mi[e]=parts.size();parts.push_back(e);sm.push_back(s);}
 }
 cmp.resize(parts.size());by.resize(256);
 for(int i=0;i<(int)parts.size();i++)by[sm[i]].push_back(i);
 for(int i=0;i<(int)parts.size();i++)for(int j:by[sm[i]])if(conn(parts[i],parts[j]))cmp[i].push_back(j);
 vector<U> rows(105);
 for(int i=0;i<105;i++)for(int j=0;j<105;j++)if(conn(MM[i],MM[j]))rows[i]|=U(1)<<j;
 for(auto &R:MM){
  array<int,7> A; // following entries store index of partition in paired list
  int x=0;
  for(int t=1;t<16;t++)if(__builtin_popcount((unsigned)t)==1||(__builtin_popcount((unsigned)t)==2&&(t&1))){
   M P,Q;for(int j=0;j<4;j++)((t>>j&1)?P:Q).push_back(R[j]);int k=(__builtin_popcount((unsigned)t)==1)?__builtin_ctz(t):3+__builtin_ctz(t^1);
   A[k]= (mi[P]<<10)|mi[Q];x++;
  }
  assert(x==7);spl.push_back(A);
 }
 vector<int> allowed;for(int x=0;x<16;x++)if(!(__builtin_popcount((unsigned)x)%2)){int z=x;for(int j=1;j<4;j++)z|=(1^(x&1)^((x>>j)&1))<<(3+j);allowed.push_back(z);}
 vector<E> blue,chord;
 for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)((v-u==1||v-u==n-1)?blue:chord).push_back({u,v});

 vector<array<int,numChords>> di;
 for(int e:{-1,1})for(int k=0;k<n;k++){array<int,numChords> a;for(int j=0;j<numChords;j++){auto [u,v]=chord[j];u=(u*e+k+n)%n;v=(v*e+k+n)%n;if(u>v)swap(u,v);a[j]=lower_bound(chord.begin(),chord.end(),E{u,v})-chord.begin();}di.push_back(a);}
 auto P_ix=0; // consecutive paired labels = first recursive perfect matching
 int total=0,best=106,residual=0,excluded=0; const auto start=chrono::steady_clock::now();
 for(uint64_t R=(1<<nred)-1;R<(uint64_t(1)<<numChords);){
  int r[nred],k=0;for(auto x=R;x;x&=x-1)r[k++]=__builtin_ctzll(x);
  uint64_t y=R&-R,z=R+y;R=(((R^z)>>2)/y)|z;
  int d[n]={},par[n];iota(par,par+n,0);vector<E> edges=blue;bool ok=true;
  for(int j:r){auto[u,v]=chord[j];int a=root(par,u),b=root(par,v);if(a==b||++d[u]>2||++d[v]>2){ok=false;break;}par[a]=b;edges.push_back(chord[j]);}
  if(!ok)continue;
  bool skip=false;for(auto &p:di){array<int,nred> q;for(int j=0;j<nred;j++)q[j]=p[r[j]];sort(q.begin(),q.end());if(lexicographical_compare(q.begin(),q.end(),r,r+nred)){skip=true;break;}}
  if(skip)continue;
  int lab[n][2],lc[n]={},i=0;
  for(int p=0;p<n;p++)for(int u=0;u<n;u++)if(root(par,u)==p)for(int j=0;j<2-d[u];j++)lab[u][lc[u]++]=i++;
  assert(i==8);
  bool on[1024]={},active[256]={};
  assert(parts.size()<=1024);
  unsigned adj[n]={};
  for(auto [u,v]:edges){adj[u]|=1u<<v;adj[v]|=1u<<u;}
#if FILTER
  bool forbidden=false;
  for(int u=0;u<n&&!forbidden;u++) if(lc[u]==0){
   unsigned A=adj[u];int z=0;bool claw=false;
   for(unsigned t=A;t;t&=t-1){int a=__builtin_ctz(t),k=__builtin_popcount(adj[a]&A);z+=k;claw|=k>=3;}
   if(claw||z>=8){forbidden=true;break;}
   for(unsigned t=A;t;t&=t-1){int a=__builtin_ctz(t);
    for(unsigned x=t&(t-1);x;x&=x-1){int b=__builtin_ctz(x);if((adj[a]>>b&1)&&(A&adj[a]&adj[b])){forbidden=true;break;}}
   }
  }
  if(forbidden){excluded++;continue;}
#endif
  auto leaf=[&](const array<int,n>& df,const array<int,n>& pf){
    int ports[n][2],cnt[n]={};
    for(int u=0;u<n;u++){ if(df[u]==2)continue;int p=root(pf.data(),u);ports[p][cnt[p]++]=u;if(!df[u])ports[p][cnt[p]++]=u;}
    M cur;
    auto add=[&](auto&& self,int j)->void{
     if(j==n){auto v=cur;sort(v.begin(),v.end());int id=mi.at(v);on[id]=true;active[sm[id]]=true;return;}
     if(!cnt[j])return self(self,j+1);
     int u=ports[j][0],v=ports[j][1];assert(cnt[j]==2);
     if(u==v){cur.push_back({lab[u][0],lab[u][1]});self(self,j+1);cur.pop_back();}
     else for(int i=0;i<lc[u];i++)for(int k=0;k<lc[v];k++){int a=lab[u][i],b=lab[v][k];if(a>b)swap(a,b);cur.push_back({a,b});self(self,j+1);cur.pop_back();}
    };add(add,0);
  }
  ;
  auto step=[&](auto &&self,int u,int need, array<int,n> df,array<int,n> pf)->void{
   if(need>4)return;
   if(u==n){if(need==2||need==4)leaf(df,pf);return;}
   int available[4],N=0;
   for(unsigned t=adj[u]>>(u+1);t;t&=t-1){int v=u+1+__builtin_ctz(t);if(df[v]<2&&root(pf.data(),u)!=root(pf.data(),v))available[N++]=v;}
   auto complete=[&](int m,int v,int w){
    int fneed=2-df[u]-m;
    if(fneed>lc[u]||fneed<0||need+fneed>4)return;
    auto D=df,P=pf;D[u]+=m;
    if(m){D[v]++;P[root(P.data(),v)]=root(P.data(),u);}
    if(m==2){int a=root(P.data(),u),b=root(P.data(),w);if(a==b)return;D[w]++;P[b]=a;}
    self(self,u+1,need+fneed,D,P);
   };
   complete(0,0,0);
   for(int i=0;i<N;i++){
    complete(1,available[i],0);
    if(df[u]==0)for(int j=i+1;j<N;j++)complete(2,available[i],available[j]);
   }
  };
  array<int,n> D{},Q{};iota(Q.begin(),Q.end(),0);step(step,0,0,D,Q);
  bool prev[1024];copy(on,on+1024,prev); fill(on,on+1024,false); fill(active,active+256,false);
  for(int mask=0;mask<(1<<nedge);mask++){
   int k=__builtin_popcount((unsigned)mask);
   if(k!=n-1&&k!=n-2)continue;
   array<int,n> D{},P{};iota(P.begin(),P.end(),0);bool valid=true;
   for(int x=mask;x;x&=x-1){
    auto[u,v]=edges[__builtin_ctz(x)];int a=root(P.data(),u),b=root(P.data(),v);
    if(a==b||++D[u]>2||++D[v]>2){valid=false;break;}P[a]=b;
   }
   if(!valid)continue;
   for(int i=0;i<n;i++)if(2-D[i]>lc[i]){valid=false;break;}
   if(valid)leaf(D,P);
  }
  assert(equal(on,on+1024,prev));
  bool accept[1024]={},good[1024]={};
  for(int i=0;i<(int)parts.size();i++)if(parts[i].size()<4){good[i]=true;for(int j:cmp[i])if(on[j]){good[i]=false;break;}}
  for(int i=0;i<(int)parts.size();i++)if(parts[i].size()<4){
   if(!active[sm[i]])accept[i]=true;
   else for(int j:cmp[i])if(good[j]){accept[i]=true;break;}
  }
#ifdef NO_SIX
  for(int i=0;i<(int)parts.size();i++)if(parts[i].size()==3)accept[i]=true;
#endif
  U bad=0;
  for(int j=0;j<105;j++){int v=0;for(int k=0;k<7;k++){int p=spl[j][k];v|=(accept[p>>10]&&accept[p&1023])<<k;}
   if(none_of(allowed.begin(),allowed.end(),[&](int q){return !(q&~v);}))bad|=U(1)<<j;
  }
  best=min(best,__builtin_popcountll((uint64_t)bad)+__builtin_popcountll((uint64_t)(bad>>64)));
  array<U,105> basis={};
  for(int j=0;j<105;j++)if(!(rows[P_ix]>>j&1)){U v=reduce(rows[j]&bad,basis);if(v)basis[top(v)]=v;}
  for(int j=0;j<105;j++)if((rows[P_ix]>>j&1)&&!reduce(rows[j]&bad,basis)){
   residual++;cout<<"RESIDUAL ";
   for(int k:r)cout<<chord[k].first<<","<<chord[k].second<<" ";cout<<"Qidx "<<j<<endl;
  }
  total++;if(total%250==0)cout<<"progress "<<total<<" residual "<<residual<<" min "<<best<<" filtered "<<excluded<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(total==256){cout<<"ALL 256 EXACT SUPPORT TABLES MATCH"<<endl;break;}
 }
 cout<<"TERMINAL "<<total<<" refs "<<total*48<<" residual "<<residual<<" min "<<best<<" filtered "<<excluded<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
