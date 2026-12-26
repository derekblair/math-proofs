#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using I=array<int,16>;
using Hist=array<int,16>;
int pc(int x){return popcount(unsigned(x))&1;}
template<size_t N> void walsh(array<int,N>& a){
 for(size_t b=1;b<N;b*=2)for(size_t x=0;x<N;x++)if(!(x&b)){
  int u=a[x],v=a[x+b];a[x]=u+v;a[x+b]=u-v;
 }
}
struct Pair{int t; array<I,16> bins;I mean; vector<int> cat;};
map<Hist,vector<Pair>> targets;
void mk_targets(){
 I Q,ep;
 for(int x=0;x<16;x++){
  int q=((x&1)&&(x&2))^((x&4)&&(x&8))^((x>>2)&1)^((x>>3)&1);
  Q[x]=1-2*q;ep[x]=Q[x];
 }
 walsh(ep);
 for(int &v:ep){assert(abs(v)==4);v/=4;}
 for(int E=0;E<65536;E++){
  int t=popcount(unsigned(E));
  if(t!=1&&t!=3)continue;
  I H,l;
  for(int x=0;x<16;x++){H[x]=(E>>x&1)?-ep[x]:ep[x];l[x]=-H[x];}
  walsh(H);walsh(l);
  Hist m=H;for(int &v:m)v=abs(v);sort(m.begin(),m.end());
  Pair z{t,{},H,{}};
  for(int a=0;a<16;a++)for(int j=0;j<4;j++)z.bins[a][j]=Q[a]*(-12+8*j)-3*l[a]/2;
  targets[m].push_back(z);
 }
}
using Spaces=vector<vector<int>>;
map<vector<int>,Spaces> spaces;
Spaces all_subspaces(const vector<int>&P){
 vector<int> B, S{0};
 for(int v:P)if(find(S.begin(),S.end(),v)==S.end()){
  B.push_back(v);
  int n=S.size();for(int j=0;j<n;j++)S.push_back(S[j]^v);
 }
 int k=B.size();
 assert(S.size()==P.size());
 Spaces out;
 for(unsigned pm=0;pm<(1u<<k);pm++)if(popcount(pm)==4){
  I bas{};vector<pair<int,int>>free;int i=0;
  for(int p=0;p<k;p++)if(pm>>p&1){
   bas[i]=1<<p;
   for(int c=p+1;c<k;c++)if(!(pm>>c&1))free.emplace_back(i,c);
   i++;
  }
  for(unsigned m=0;m<(1u<<free.size());m++){
   auto b=bas;
   for(size_t j=0;j<free.size();j++)if(m>>j&1)b[free[j].first]|=1<<free[j].second;
   vector<int> D{0};
   for(int j=0;j<4;j++){int n=D.size();for(int p=0;p<n;p++)D.push_back(D[p]^S[b[j]]);}
   out.push_back(move(D));
  }
 }
 const array<int,9> n={0,0,0,0,1,31,651,11811,200787};
 assert(out.size()==size_t(n[k]));
 return out;
}
map<int,long long> periods;
long long input=0,dir=0,parity_pass=0,mean_pass=0,spectral_pass=0;
bool matching(const array<array<int,16>,16>&O,const I&M,const Pair&T) {
 I opts{};
 for(int i=0;i<16;i++){
  for(int j=0;j<16;j++)for(int ph: {1,-1})if(ph*M[i]==T.mean[j]){
   bool ok=true;
   for(int x:O[i])if(find(T.bins[j].begin(),T.bins[j].begin()+4,ph*x)==T.bins[j].begin()+4){ok=false;break;}
   if(ok)opts[i]|=1<<j;
  }
  if(!opts[i])return false;
 }
 array<int,16> mate;mate.fill(-1);
 auto dfs=[&](auto&&self,int i,int &seen)->bool{
  for(int a=opts[i]&~seen;a;a&=a-1){
   int j=countr_zero(unsigned(a));if(seen>>j&1)continue;
   seen|=1<<j;
   if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;return true;}
  }
  return false;
 };
 for(int i=0;i<16;i++){int s=0;if(!dfs(dfs,i,s))return false;}
 return true;
}
void positive_control(){
 bool any=false;
 for(const auto& [_,bank]:targets)for(const auto &T:bank){
  array<array<int,16>,16> O{};
  bool ok=true;
  for(int j=0;j<16&&ok;j++){
   bool made=false;
   for(int a=0;a<=16&&!made;a++)for(int b=0;a+b<=16&&!made;b++)
    for(int c=0;a+b+c<=16&&!made;c++){
     int d=16-a-b-c;
     I n{a,b,c,d};
     int s=0;for(int k=0;k<4;k++)s+=n[k]*T.bins[j][k];
     if(s!=16*T.mean[j])continue;
     int i=0;
     for(int k=0;k<4;k++)for(int q=0;q<n[k];q++)O[j][i++]=T.bins[j][k];
     made=true;
    }
   ok=made;
  }
  if(ok){
   assert(matching(O,T.mean,T));
   auto M=T.mean;
   M[0]+=100;
   assert(!matching(O,M,T));
   any=true;
   break;
  }
 }
 assert(any);
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 mk_targets();positive_control();string line;
 while(getline(cin,line)){
  if(!line.starts_with("candidate "))continue;
  ++input;

  istringstream in(line);string _;
  int wt,e,sg;array<int,5> ex;
  in>>_>>wt>>e;for(int &x:ex)in>>x;in>>sg;
  array<int,256> raw{},g{},C{};
  raw[0]=1;for(int i=0;i<8;i++)raw[1<<i]=1;
  for(int i=0;i<5;i++){assert(!raw[ex[i]]);raw[ex[i]]=1-2*(sg>>i&1);}
  walsh(raw);int ww=0,ee=0;
  for(int i=0;i<256;i++){g[i]=(raw[i]%3+4)%3-1;ww+=g[i]!=0;ee+=g[i]*raw[i];}
  assert(wt==149&&ww==149&&ee==e);
  walsh(g);
  // Bit 1 of odd G modulo 8 is affine. Undo it with a character;
  // then the signed residue is exactly its unsigned residue class.
  int b=0;
  for(int i=0;i<8;i++)b|=(((g[1<<i]^g[0])>>1)&1)<<i;
  for(int x=0;x<256;x++){
   assert((g[x]&1)==1 && (((g[x]^g[0])>>1)&1)==pc(b&x));
   if(pc(b&x))g[x]=-g[x];
   C[x]=((g[x]>>1)^(g[x]>>2))&1;
  }
  // C is quadratic. Compute its polar kernel, intersect with the
  // zero derivative at zero. Cross-check the reconstructed ANF.
  I R{};array<int,256> table{};
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
   int v=C[0]^C[1<<i]^C[1<<j]^C[(1<<i)^(1<<j)];
   R[i]|=v<<j;R[j]|=v<<i;
   if(v)for(int x=0;x<256;x++)if((x>>i&1)&&(x>>j&1))table[x]^=1;
  }
  int L=0;for(int i=0;i<8;i++)L|=(C[1<<i]^C[0])<<i;
  vector<int>P;
  for(int d=0;d<256;d++){
   assert((table[d]^pc(L&d)^C[0])==C[d]);
   int derivative=0;for(int i=0;i<8;i++)if(d>>i&1)derivative^=R[i];
   if(!derivative&&C[d]==C[0])P.push_back(d);
  }
  if(input%4096==1)for(int d=0;d<256;d++){
   bool actual=true;for(int x=0;x<256;x++)if(C[x]!=C[x^d]){actual=false;break;}
   assert(actual==binary_search(P.begin(),P.end(),d));
  }
  periods[P.size()]++;
  if(P.size()<16)continue;
  if(!spaces.count(P)){
   Spaces d;
   if(P.size()==16)d.push_back(P);
   else d=all_subspaces(P);
   spaces[P]=d;
  }
  for(const auto&D:spaces[P]){
   ++dir;
   bool seen[256]{};
   I M{};array<array<int,16>,16> O{};
   int j=0;
   bool good=true;
   for(int a=0;a<256;a++)if(!seen[a]){
    int n=0;
    for(int d:D){int x=a^d;seen[x]=true;O[j][n++]=g[x];M[j]+=g[x];assert((g[x]&7)==(g[a]&7));}
    assert(M[j]%16==0);
    if((M[j]/16&3)!=2){good=false;break;}
    M[j++]/=16;
   }
   if(!good)continue;
   ++parity_pass;
   Hist t=M;for(int&x:t)x=abs(x);sort(t.begin(),t.end());
   auto it=targets.find(t);if(it==targets.end())continue;
   ++mean_pass;
   set<int> poss;
   for(const Pair&T:it->second)if(matching(O,M,T))poss.insert(T.t);
   if(!poss.empty()){
    ++spectral_pass;
    cout<<line<<" P "<<P.size()<<" D ";
    for(int d:D)cout<<d<<',';
    cout<<" t";for(int z:poss)cout<<' '<<z;cout<<'\n';
   }
  }
 }
 assert(input==713426 && dir==39669883 && parity_pass==10880 && mean_pass==10880 && spectral_pass==0);
 cout<<"TOTAL "<<input<<' '<<dir<<' '<<parity_pass<<' '<<mean_pass<<' '<<spectral_pass<<'\n';
 for(auto [k,v]:periods)cout<<"period "<<k<<' '<<v<<'\n';
}
