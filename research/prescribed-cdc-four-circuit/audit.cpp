#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Cuts=array<unsigned char,16>;
using Pair=pair<Mask,Mask>;
struct Hash{size_t operator()(const Pair&p) const noexcept {return p.first^(p.second*0xa24baed4963ee407ULL)^(p.first>>29);}};
struct State{Mask f;Cuts c;};
Mask code(const Cuts& a){Mask x=0; for(int i=15;i>=0;i--)x=x*5+a[i];return x;}
int profile_perm[24][64],cut_perm[24][16],pal[4][64];
Mask M(const int *table,Mask a) {
  Mask r=0;while(a){auto i=countr_zero(a);a&=a-1;r|=Mask(1)<<table[i];}
  return r;
}
void maps(){
 int p[4]={0,1,2,3},j=0;
 do {
  for(int a=0;a<64;a++){
   int f[4]={a%4,(a/4)%4,a/16,0};
   f[3]=1^f[0]^f[1]^f[2];
   profile_perm[j][a]=f[p[0]]+4*f[p[1]]+16*f[p[2]];
  }
  for(int m=0;m<16;m++) {
   int q=0;for(int i=0;i<4;i++) if(m>>i&1)q|=1<<p[i];
   cut_perm[j][m]=q;
  }
  j++;
 } while(next_permutation(p,p+4));
 for(int inc=1;inc<=3;inc++){
  int g[]={0,1,2,3};swap(g[1],g[inc]);
  for(int a=0;a<64;a++)pal[inc][a]=g[a%4]+4*g[a/4%4]+16*g[a/16];
 }
}
State relabel(const State &s,int j) {
 State a{M(profile_perm[j],s.f),{}};
 for(int i=0;i<16;i++)a.c[i]=s.c[cut_perm[j][i]];
 return a;
}
Mask xors(Mask a,Mask b){
 if(popcount(a)+popcount(b)>64)return ~Mask(0);
 Mask z=0;
 while(a){unsigned i=countr_zero(a);a&=a-1;
  for(Mask w=b;w;w&=w-1){unsigned j=countr_zero(w);z|=Mask(1)<<(i^j);}
 }
 return z;
}
unordered_map<Pair,Mask,Hash> memo;
Mask joined(Mask a,Mask b){
 if(a>b)swap(a,b);
 auto k=Pair(a,b);auto it=memo.find(k);
 if(it!=memo.end())return it->second;
 auto y=xors(M(pal[2],a),M(pal[3],b))|xors(M(pal[3],a),M(pal[2],b));
 memo.emplace(k,y);return y;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 maps();
 ifstream in(argv[1]);
 vector<State> base;vector<vector<State>> orbits;
 unordered_set<Pair,Hash> all;
 for(string s;in>>s;){
  if(s[0]=='#'){getline(in,s);continue;}
  size_t off=0;Mask f=stoull(s,&off,16);
  if(off!=s.size()||f==0||f==~Mask(0))return 3;
  State st{f,{}};
  string digits;in>>digits;if(digits.size()!=16)return 4;for(int i=0;i<16;i++){int d=digits[i]-'0';if(d<0||d>4)return 4;st.c[i]=d;}
  if(st.c[0]!=0)return 5;
  if(all.count({st.f,code(st.c)}))return 6;
  base.push_back(st);vector<State> orb;
  for(int j=0;j<24;j++){
   auto x=relabel(st,j);
   if(all.emplace(x.f,code(x.c)).second)orb.push_back(x);
  }
  orbits.push_back(orb);
 }
 if(base.size()!=2871)return 7;
 for(int mark=0;mark<4;mark++){
  State st{Mask(1)<<(mark==3?0:1<<(2*mark)),{}};
  for(int m=0;m<16;m++)st.c[m]=m>>mark&1;
  if(!all.count({st.f,code(st.c)}))return 8;
 }
 uint64_t pairs=0, disjoint=0, filtered=0, closed=0;
 for(size_t i=0;i<base.size();i++)
  for(size_t j=0;j<=i;j++)
   for(const auto &b:orbits[j]){
    const auto&a=base[i];pairs++;
    if(!(a.f&b.f)){
      ++disjoint; bool small=false;
      for(int s=1;s<=14;s++)if(a.c[s]+b.c[s]<4)small=true;
      if(!small){cerr<<"compatible cut but disjoint flux: "<<i<<" "<<j<<endl;return 9;}
    }
    Mask f=joined(a.f,b.f);
    if(f==~Mask(0)){filtered++;continue;}
    Cuts K{};
    for(int s=0;s<16;s++) {
     int direct=a.c[s]+b.c[s];
     int other=1+a.c[15-s]+b.c[15-s];
     K[s]=min({4,direct,other});
    }
    if(!all.count({f,code(K)})){
      cerr<<"not closed: "<<i<<" "<<j<<" flux "<<hex<<f<<endl;
      return 10;
    }
    closed++;
   }
 cout<<"checked states "<<base.size()<<" labeled orbit states "<<all.size()<<endl;
 cout<<"relative joins "<<pairs<<" disjoint "<<disjoint<<" nonfull closed "<<closed<<" full absorbed "<<filtered<<endl;
 cout<<"closure and no robust disjoint pair verified"<<endl;
}
