#include <array>
#include <unordered_map>
#include <set>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <bit>
#include <algorithm>
#include <string>
using namespace std;
constexpr int NMAX=34,W=32;
using Bit=array<uint64_t,W>;
using E=array<int,3>;
vector<E> pool;
map<E,int> id;
vector<Bit> forbid,soft,strong,phased;
array<Bit,NMAX> inc{};
Bit soft1{};
vector<vector<vector<int>>> strict_high,soft_high,negative_high;
vector<int> answer;
uint64_t nodes=0,limit;
int layers;
bool stopped=false;
#include <unordered_map>
inline void setbit(Bit& a,int i){a[i/64]|=1ULL<<(i%64);}
inline bool has(Bit const&a,int i){return a[i/64]>>(i%64)&1;}
inline void reset(Bit& a,int i){a[i/64]&=~(1ULL<<(i%64));}
template<typename F> void iterate(Bit const& a,F f){
 for(int j=0;j<layers;j++)for(auto b=a[j];b;b&=b-1)f(j*64+countr_zero(b));
}
bool hit(Bit const& a,Bit const& b){for(int z=0;z<layers;z++)if(a[z]&b[z])return true;return false;}
void exclude(Bit& a,Bit const& b){for(int z=0;z<layers;z++)a[z]&=~b[z];}
bool empty(Bit const &a){for(int z=0;z<layers;z++)if(a[z])return false;return true;}
bool can11_plain(vector<uint16_t> const& soft,vector<uint16_t> const& strict,vector<uint16_t> const& phase,unsigned nPicked){
 if(!phase.empty())return false;
 if(strict.empty()){
   for(unsigned i=0;i<soft.size();i++)for(unsigned j=0;j<i;j++)if(!(soft[i]&soft[j]))
     for(unsigned k=0;k<j;k++)if(!(soft[k]&(soft[i]|soft[j])))return false;
   return true;
 }
 const unsigned all=(1u<<(nPicked+4))-1;
 const unsigned base=*min_element(strict.begin(),strict.end(),[](unsigned a,unsigned b){return popcount(a)<popcount(b);});
 const unsigned n=popcount(base);
 if(n>4)return true;
 vector<unsigned> V;for(unsigned x=base;x;x&=x-1)V.push_back(x&(-x));
 vector<pair<unsigned,unsigned>> requirements;
 for(unsigned x:strict)requirements.push_back({x,7});
 for(unsigned x:soft)requirements.push_back({x,4});
 int counts[5]{};
 for(unsigned out=0;out<=4;out++){
  if(n+out<4)continue;
  auto rec=[&](auto&& self,unsigned j,unsigned left,unsigned used)->bool{
    if(j==n){
      if(left||used+out<4)return false;
      vector<unsigned> masks,need;
      int m=0;for(unsigned i=0;i<n;i++)m=max(m,counts[i]);
      const unsigned maximum=min(6,7-m);
      unsigned candidates=all&~base;
      for(auto [m,t]:requirements){
        unsigned q=0;
        for(unsigned i=0;i<n;i++)if(m&V[i])q+=counts[i];
        if(q>=t)continue;
        if(t-q>out||!(m&candidates))return false;
        masks.push_back(m&candidates);need.push_back(t-q);
      }
      unsigned outer_counts[20]{};
      auto outside=[&](auto&& self,unsigned left,unsigned filled,unsigned allowed)->bool{
        if(used+filled+left<4)return false;
        unsigned choice=0;int score=-1;
        for(unsigned i=0;i<need.size();i++)if(need[i]){
          if(need[i]>left)return false;
          const unsigned options=masks[i]&allowed;
          if(!options)return false;
          int s=16*need[i]-popcount(options);
          if(s>score){score=s;choice=options;}
        }
        if(!choice)return true;
        for(unsigned x=choice;x;x&=x-1){
          const unsigned bit=x&-x,index=countr_zero(bit);
          const bool first=outer_counts[index]++==0;
          unsigned changed=0;
          for(unsigned i=0;i<need.size();i++)if(need[i]&&(masks[i]&bit)){--need[i];changed|=1u<<i;}
          const bool okay=self(self,left-1,filled+first,outer_counts[index]==maximum ? allowed&~bit:allowed);
          for(unsigned i=0;i<need.size();i++)if(changed&(1u<<i))++need[i];
          --outer_counts[index];
          if(okay)return true;
        }
        return false;
      };
      // More than 32 live deficits is only a relaxation, since outside's
      // bookkeeping stores the modified deficits as a 32-bit mask.
      if(need.size()>32)return true;
      return outside(outside,out,0,candidates);
    }
    for(unsigned z=0;z<=min(left,6u);z++){
      bool okay=true;for(unsigned h=0;h<j;h++)if(counts[h]+z>7)okay=false;if(!okay)continue;
      counts[j]=z;
      if(self(self,j+1,left-z,used+(z>0)))return true;
    }
    return false;
  };
  if(rec(rec,0,11-out,0))return true;
 }
 return false;
}

struct KeyHash {
 size_t operator()(vector<uint16_t>const& x)const {
  uint64_t h=0x243f6a8885a308d3ULL;
  for(unsigned z:x)h=(h^(z+0x9e37))*0x9e3779b97f4a7c15ULL;
  return h;
 }
};
unordered_map<vector<uint16_t>,bool,KeyHash> memo;
bool can10(vector<uint16_t>const &S,vector<uint16_t>const &Q,vector<uint16_t>const &F,unsigned n){
 if(F.size()>1)return false;
 if(F.empty()&&Q.empty()&&S.size()<3)return true;
 vector<uint16_t> key;
 key.reserve(2+S.size()+Q.size()+F.size());
 key.push_back(n);
 unsigned start=key.size();key.insert(key.end(),S.begin(),S.end());sort(key.begin()+start,key.end());
 key.push_back(0);start=key.size();key.insert(key.end(),Q.begin(),Q.end());sort(key.begin()+start,key.end());
 key.push_back(0);start=key.size();key.insert(key.end(),F.begin(),F.end());sort(key.begin()+start,key.end());
 const auto it=memo.find(key);if(it!=memo.end())return it->second;
 const bool q=can11_plain(S,Q,F,n);
 if(memo.size()>=350000)memo.clear();
 memo.emplace(std::move(key),q);
 return q;
}

void demand(vector<uint16_t>& A,uint16_t T){
 for(auto q:A)if((q&T)==q)return;
 std::erase_if(A,[&](auto q){return (q&T)==T;});
 A.push_back(T);
}
bool solve(Bit const &a, Bit const &picked, uint64_t open,vector<uint16_t>const &softset,vector<uint16_t>const &strictset,vector<uint16_t>const &phaseset){
 if(nodes&&nodes%100000==0)cerr<<"progress "<<nodes<<endl;
 if(++nodes>limit){stopped=true;return false;}
 if(!open) return true;
 int k=-1,small=100000;
 uint64_t candidate=open;
 while(candidate) {
   int i=countr_zero(candidate);candidate&=candidate-1;
   int cnt=0;
   for(int j=0;j<layers;j++)cnt+=popcount(a[j]&inc[i][j]);
   if(cnt<small){small=cnt;k=i;if(!cnt)return false;}
 }
 uint64_t rest=open&~(1ULL<<k);
 for(int j=0;j<layers;j++){
  uint64_t b=a[j]&inc[k][j];
  while(b){
    int v=j*64+countr_zero(b);b&=b-1;
    Bit q=a,u=picked;setbit(u,v);exclude(q,forbid[v]);
    bool ok=true;
    for(auto const& C:negative_high[v]){
      int missing=0,last=0;
      for(int x:C) if(!has(u,x)){
         if(!has(q,x)){missing=2;break;}
         last=x;if(++missing==2)break;
      }
      if(!missing){ok=false;break;}
      if(missing==1)reset(q,last);
    }
    if(!ok)continue;
    const auto w=uint16_t(1)<<answer.size();
    auto A=strictset,F=phaseset;
    for(unsigned i=0;i<answer.size();i++)if(has(phased[v],answer[i]))demand(F,w|(1u<<i));
    auto demand_anchor=[&](unsigned z){demand(A,z);};
    for(unsigned i=0;i<answer.size();i++)if(has(strong[v],answer[i])){
      demand_anchor(w|(1u<<i));if(!ok)break;
    }
    if(!ok)continue;
    for(auto const& C:strict_high[v]){
      if(!all_of(C.begin(),C.end(),[&](int z){return has(u,z);}))continue;
      int mask=w;
      for(unsigned i=0;i<answer.size();i++)if(find(C.begin(),C.end(),answer[i])!=C.end())mask|=1u<<i;
      demand_anchor(mask);if(!ok)break;
    }
    if(!ok)continue;
    auto next=softset;
    if(has(soft1,v))demand(next,w);
    if(hit(soft[v],picked)){
      for(unsigned i=0;i<answer.size();i++)if(has(soft[v],answer[i]))demand(next,w|(1u<<i));
    }
    if(!can10(next,A,F,answer.size()+1))continue;
    for(auto const& C:soft_high[v]){
      bool all=true;
      for(int x:C)if(!has(u,x)){all=false;break;}
      if(all){
         uint16_t H=w;
         for(unsigned i=0;i<answer.size();i++)if(std::find(C.begin(),C.end(),answer[i])!=C.end())H|=1u<<i;
         demand(next,H);
         if(!can10(next,A,F,answer.size()+1)){ok=false;break;}
      }
    }
    if(!ok)continue;
    answer.push_back(v);
    if(solve(q,u,rest&~(1ULL<<(pool[v][0]+pool[v][1]-k)),next,A,F))return true;
    answer.pop_back();
    if(stopped)return false;
  }
 }
 return false;
}

int main(int argc,char**argv){
 // pool, strict binary, soft unary (3 ints), soft binary, soft high,
 // additional strict scalar support clauses and node limit.
 assert(argc==10);limit=stoull(argv[9]);ifstream Z(argv[8]); assert(Z);ifstream D(argv[7]); assert(D);
 ifstream P(argv[1]),B(argv[2]),U(argv[3]),S(argv[4]),H(argv[5]),J(argv[6]);assert(P&&B&&U&&S&&H&&J);
 E e,f;int k;
 while(P>>e[0]>>e[1]>>e[2]){assert(4<=e[0]&&e[0]<e[1]&&e[1]<34);id[e]=pool.size();pool.push_back(e);}
 layers=(pool.size()+63)/64;assert(layers<=W);
 forbid.assign(pool.size(),Bit{});soft.assign(pool.size(),Bit{});strong.assign(pool.size(),Bit{});phased.assign(pool.size(),Bit{});
 strict_high.resize(pool.size());soft_high.resize(pool.size());negative_high.resize(pool.size());
 Bit A={},picked={};
 for(int i=0;i<pool.size();i++){e=pool[i];setbit(A,i);setbit(inc[e[0]],i);setbit(inc[e[1]],i);}
 for(int i=0;i<pool.size();i++){e=pool[i];for(int j=0;j<layers;j++)forbid[i][j]=inc[e[0]][j]|inc[e[1]][j];}
 while(B>>e[0]>>e[1]>>e[2]>>f[0]>>f[1]>>f[2]>>k){assert(k==4||k==8||k==16||k==32);int a=id.at(e),b=id.at(f);setbit(strong[a],b);setbit(strong[b],a);}
 
  int fphase,fk,sphase,sk;
  int phase_count=0;
  while(D>>e[0]>>e[1]>>e[2]>>f[0]>>f[1]>>f[2]>>fphase>>fk>>sphase>>sk){
    assert(fphase!=sphase&&min(fphase,sphase)>=0&&max(fphase,sphase)<7);
    if(id.count(e)&&id.count(f)){int a=id.at(e),b=id.at(f);setbit(forbid[a],b);setbit(forbid[b],a);phase_count++;}
  }
  cerr<<"raised phase pairs "<<phase_count<<endl;
 while(U>>e[0]>>e[1]>>e[2])if(id.count(e))setbit(soft1,id.at(e));
 while(S>>e[0]>>e[1]>>e[2]>>f[0]>>f[1]>>f[2]>>k)if(id.count(e)&&id.count(f)){int a=id.at(e),b=id.at(f);setbit(soft[a],b);setbit(soft[b],a);}
 auto higher=[&](istream &s,bool weak){
   while(s>>k){vector<int> C;assert(k>0);
    for(int i=0;i<k;i++){s>>e[0]>>e[1]>>e[2];if(id.count(e))C.push_back(id.at(e));}
    if(C.size()!=k)continue;
    if(weak){for(int z:C)soft_high[z].push_back(C);}
    else if(k==1)reset(A,C[0]);
    else if(k==2){setbit(strong[C[0]],C[1]);setbit(strong[C[1]],C[0]);}
    else{for(int z:C)strict_high[z].push_back(C);}
   }
 };
 higher(H,true);higher(J,false);
 while(Z>>k){
   vector<int> C;assert(k>0);
   for(int i=0;i<k;i++){Z>>e[0]>>e[1]>>e[2];if(id.count(e))C.push_back(id.at(e));}
   if(C.size()!=k)continue;
   if(k==1)reset(A,C[0]);
   else if(k==2){setbit(forbid[C[0]],C[1]);setbit(forbid[C[1]],C[0]);}
   else for(int z:C)negative_high[z].push_back(C);
 } 
 const bool ok=solve(A,picked,(1ULL<<34)-16,{},{},{});
 for(int a:answer){e=pool[a];cout<<e[0]<<" "<<e[1]<<" "<<e[2]<<endl;}
 cerr<<(ok?"SAT":stopped?"LIMIT":"EXHAUSTED")<<" "<<nodes<<endl;
}
