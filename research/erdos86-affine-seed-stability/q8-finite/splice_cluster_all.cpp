#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <numeric>
#include <queue>
#include <cstdint>
#include <vector>
using namespace std;
using U=unsigned;
using Word=__uint128_t;
using Masks=array<Word,7>;
Masks masks(const array<int,128>& a){
 Masks z{};
 for(int d=0;d<7;++d)for(int x=0;x<128;++x)
  if(!(x>>d&1) && (a[x]>>d&1))z[d]|=Word(1)<<x;
 return z;
}
int pc(Word x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
bool lower(const Masks&a,const Masks&b,int cap){
 Word free=~Word(0);
 int m=0;
 for(int i=0;i<7;++i){
  const int step=1<<i;
  const Word match=a[i]&b[i]&free&(free>>step);
  free^=match|(match<<step);
  m+=pc(match);
  if(m>cap)return true;
 }
 return false;
}

struct Facet{int n,s,i,k; array<int,128> a;};
int I[128],D[128],M[128]; unsigned long long visit[128],tick;
bool visitLeft[128];
bool augment(int x){
 for(U a=I[x];a;a&=a-1){
  int y=x^(1<<countr_zero(a)); if(visit[y]==tick)continue;
  visit[y]=tick;
  if(M[y]<0||augment(M[y])){M[y]=x;D[x]=y;return true;}
 }
 return false;
}
int matching(const array<int,128>&a,const array<int,128>&b,int t,int cap,vector<int>& independent){
 fill(M,M+128,-1);fill(D,D+128,-1);
 int m=0;
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)){
   int mask=I[x]=a[x]&b[x^t];
   for(U e=mask;e;e&=e-1){
    int y=x^(1<<countr_zero(e));
    if(M[y]<0){M[y]=x;D[x]=y;if(++m>cap)return m;break;}
   }
 }
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)&&D[x]<0){
  ++tick;
  if(augment(x)&&++m>cap)return m;
 }
 if(m>cap)return m;
 fill(visitLeft,visitLeft+128,false); ++tick;
 queue<int> q;
 for(int x=0;x<128;x++)if(!(popcount(U(x))&1)&&D[x]<0){visitLeft[x]=true;q.push(x);}
 while(!q.empty()){
  int x=q.front();q.pop();
  for(U e=I[x];e;e&=e-1){
   int y=x^(1<<countr_zero(e));if(y==D[x]||visit[y]==tick)continue;
   visit[y]=tick;assert(M[y]>=0);
   if(!visitLeft[M[y]]){visitLeft[M[y]]=true;q.push(M[y]);}
  }
 }
 independent.clear();
 for(int x=0;x<128;x++)if((popcount(U(x))&1)?visit[x]!=tick:visitLeft[x])independent.push_back(x);
 assert(int(independent.size())==128-m);
 return m;
}

using Adj = array<int,128>;
struct Group {vector<pair<int,Adj>> rows; Adj core; vector<Masks> fixed; Masks fixedCore; int maxm=0; vector<int> count;};
struct Align {Adj a; array<Masks,128> shifts;};
void transform(const Adj& a,const Adj& perm,const array<Word,7>& low, Align& b){
 for(int x=0;x<128;++x)b.a[perm[x]]=perm[a[x]];
 b.shifts[0]=masks(b.a);
 for(U t=1;t<128;++t){
  int q=countr_zero(t),step=1<<q;
  for(int d=0;d<7;++d){
   Word v=b.shifts[t&(t-1)][d];
   b.shifts[t][d]=q==d?v:((v&low[q])<<step)|((v&~low[q])>>step);
  }
 }
}
int main(int argc,char** argv){
 int n;cin>>n;vector<Group> f(n);
 vector<int> origin;
 for(auto &g:f){
  int sz;cin>>sz;assert(sz>0);
  g.core.fill(127);
  for(int j=0;j<sz;++j){
    int index;Adj a;cin>>index;
    int s=0;
    for(int x=0;x<128;++x){cin>>a[x];assert(a[x]>=0&&a[x]<128);s+=popcount(U(a[x]));g.core[x]&=a[x];}
    assert(s%2==0&&s<=608);
    g.count.push_back(s/2);g.maxm=max(g.maxm,s/2);
    origin.push_back(index);
    g.rows.push_back({index,a});
    g.fixed.push_back(masks(a));
  }
  g.fixedCore=masks(g.core);
 }
 sort(origin.begin(),origin.end());assert(origin.size()==604);
 for(int j=0;j<604;j++)assert(origin[j]==j);
 int first=argc>1?stoi(argv[1]):0,last=argc>2?stoi(argv[2]):n;
 vector<int> ind;
 array<Word,7> low{};
 for(int q=0;q<7;++q)for(int x=0;x<128;++x)
  if(!(x>>q&1))low[q]|=Word(1)<<x;
 for(int j=first;j<min(last,n);j++){
  uint64_t leaf=0,skipped=0,group_align=0;
  auto &G=f[j];
  array<int,7> p;iota(p.begin(),p.end(),0);
  Align b;vector<Align> rows(G.rows.size());
  do {
   Adj perm;perm[0]=0;
   for(U x=1;x<128;x++)perm[x]=perm[x&(x-1)]|(1<<p[countr_zero(x)]);
   transform(G.core,perm,low,b);
   for(size_t z=0;z<G.rows.size();++z)transform(G.rows[z].second,perm,low,rows[z]);
   for(int i=0;i<=j;i++){
    auto &F=f[i];
    const int cap=F.maxm+G.maxm+128-683;
    uint64_t nleaves=i==j?G.rows.size()*(G.rows.size()+1)/2:F.rows.size()*G.rows.size();
    for(int t=0;t<128;t++){
     ++group_align;
     if(lower(F.fixedCore,b.shifts[t],cap)||matching(F.core,b.a,t,cap,ind)>cap){
       skipped+=nleaves;continue;
     }
     for(size_t x=0;x<F.rows.size();++x)for(size_t y=0;y<G.rows.size();++y){
      if(i==j&&x>y)continue;
      ++leaf;
      const int leafcap=F.count[x]+G.count[y]+128-683;
      if(lower(F.fixed[x],rows[y].shifts[t],leafcap))continue;
      int m=matching(F.rows[x].second,rows[y].a,t,leafcap,ind);
      if(m<=leafcap){
       cout<<"WITNESS "<<F.count[x]+G.count[y]+128-m<<" rows "<<F.rows[x].first<<" "<<G.rows[y].first<<" perm ";
       for(int v:p)cout<<v<<' ';cout<<" t "<<t<<" cross ";
       for(int v:ind)cout<<v<<' ';cout<<endl;return 0;
      }
     }
    }
   }
  } while(next_permutation(p.begin(),p.end()));
  cerr<<"group "<<j<<" size "<<G.rows.size()<<" group alignments "<<group_align<<" exact leaves "<<leaf
      <<" certified skipped leaves "<<skipped<<endl;
 }
 return 0;
}
