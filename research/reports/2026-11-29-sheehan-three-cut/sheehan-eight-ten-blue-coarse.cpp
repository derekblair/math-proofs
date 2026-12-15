#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using E=pair<int,int>;using M=vector<E>;using U=__uint128_t;
map<M,int> mi;vector<M> parts;vector<int> subsets[11];vector<array<int,7>> spl;vector<vector<int>> cmp,by;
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
int root(int *P,int u){while(P[u]!=u)u=P[u];return u;}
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
 for(int s=0;s<(1<<nedge);s++){int k=__builtin_popcount((unsigned)s);if(k>=n-3&&k<=n-1)subsets[k].push_back(s);}
 vector<array<int,numChords>> di;
 for(int e:{-1,1})for(int k=0;k<n;k++){array<int,numChords> a;for(int j=0;j<numChords;j++){auto [u,v]=chord[j];u=(u*e+k+n)%n;v=(v*e+k+n)%n;if(u>v)swap(u,v);a[j]=lower_bound(chord.begin(),chord.end(),E{u,v})-chord.begin();}di.push_back(a);}
 auto P_ix=0; // consecutive paired labels = first recursive perfect matching
 int total=0,best=106,residual=0;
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
  for(int a:{n-3,n-2,n-1})for(int mask:subsets[a]){
    int df[n]={},pf[n];iota(pf,pf+n,0);bool valid=true;
    for(int x=mask;x;x&=x-1){auto[u,v]=edges[__builtin_ctz(x)];int s=root(pf,u),t=root(pf,v);if(s==t||++df[u]>2||++df[v]>2){valid=false;break;}pf[s]=t;}
    if(!valid)continue;
    int ports[n][2],cnt[n]={};
    for(int u=0;u<n;u++){if(2-df[u]>lc[u]){valid=false;break;} if(df[u]==2)continue;int p=root(pf,u);ports[p][cnt[p]++]=u;if(!df[u])ports[p][cnt[p]++]=u;}
    if(!valid)continue;
    M cur;
    auto add=[&](auto&& self,int j)->void{
     if(j==n){auto v=cur;sort(v.begin(),v.end());int id=mi.at(v);on[id]=true;active[sm[id]]=true;return;}
     if(!cnt[j])return self(self,j+1);
     int u=ports[j][0],v=ports[j][1];assert(cnt[j]==2);
     if(u==v){cur.push_back({lab[u][0],lab[u][1]});self(self,j+1);cur.pop_back();}
     else for(int i=0;i<lc[u];i++)for(int k=0;k<lc[v];k++){int a=lab[u][i],b=lab[v][k];if(a>b)swap(a,b);cur.push_back({a,b});self(self,j+1);cur.pop_back();}
    };add(add,0);
  }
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
  total++;if(total%1000==0)cout<<"progress "<<total<<" residual "<<residual<<" min "<<best<<endl;
 }
 cout<<"TERMINAL "<<total<<" refs "<<total*48<<" residual "<<residual<<" min "<<best<<endl;
}

