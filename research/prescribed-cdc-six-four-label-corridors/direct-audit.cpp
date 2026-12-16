#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using P=array<int,4>;using State=tuple<array<U,6>,int,int>;
const P ident{0,1,2,3},swapAB{0,2,1,3},swapBC{0,1,3,2};
vector<P> perms;
int code(P p){auto i=find(perms.begin(),perms.end(),p);if(i==perms.end())abort();return i-perms.begin();}
int mapColor(int x,P p){
 int y=0;
 for(int j=0;j<3;j++)y|=p[(x>>(2*j))&3]<<(2*j);
 return y;
}
U leftBits[6][8][256], plusBits[64][8][256];
U scatter(U x,U table[8][256]){
 U y=0;for(int j=0;j<8;j++)y|=table[j][(x>>(j*8))&255];return y;
}
int word(int mask,int colour){
 int x=0;for(int j=1;j<4;j++)if((mask>>j)&1)x|=colour<<(2*(j-1));return x;
}
vector<int> entries(U x){vector<int> q;while(x){q.push_back(__builtin_ctzll(x));x&=x-1;}return q;}
bool periodic(U x,int mask){
 int a=word(mask,1),b=word(mask,2);
 return scatter(x,plusBits[a])==x&&scatter(x,plusBits[b])==x;
}
U fork(U a,U b){
 U y=0;const auto cCycle=P{0,3,1,2};
 for(int x:entries(a))for(int w:entries(b)){
  int p=mapColor(x,swapAB)^mapColor(w,cCycle);
  y|=1ULL<<p;y|=1ULL<<mapColor(p,swapBC);
 }
 return y;
}
vector<U> getAlphabet(vector<int> clusters){
 set<U> all;
 for(int p:clusters){
  vector<U> list;set<U> have;
  auto insert=[&](U x){if(have.insert(x).second)list.push_back(x);};
  for(int j=0;j<4;j++)if(p>>j&1)insert(1ULL<<word((1<<j)^1,1));
  for(size_t i=0;i<list.size();i++)for(size_t j=0;j<=i;j++){
   U a=list[i],b=list[j];
   // Mark support p can omit coordinate zero: first return to the original
   // normalisation at the least active mark in this partition part.
   int t=word((1<<__builtin_ctz(p))^1,1);
   U h=scatter(fork(scatter(a,plusBits[t]),scatter(b,plusBits[t])),plusBits[t]);
   bool pure=false;
   for(int q=0;q<16;q++)if((q&p)==q&&__builtin_popcount(q)==2) pure|=periodic(h,q);
   if(!pure)insert(h);
  }
  all.insert(have.begin(),have.end());
 }
 return vector<U>(all.begin(),all.end());
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 P p=ident;do perms.push_back(p);while(next_permutation(p.begin()+1,p.end()));
 for(int t=0;t<6;t++)for(int j=0;j<8;j++)for(int x=1;x<256;x++)leftBits[t][j][x]=leftBits[t][j][x&(x-1)]|(1ULL<<mapColor(j*8+__builtin_ctz(x),perms[t]));
 for(int d=0;d<64;d++)for(int j=0;j<8;j++)for(int x=1;x<256;x++)plusBits[d][j][x]=plusBits[d][j][x&(x-1)]|(1ULL<<((j*8+__builtin_ctz(x))^d));
 bool is22=string(argv[1])=="22";auto Q=is22?getAlphabet({3,12}):getAlphabet({7,8});
 if(Q.size()!=(is22?10:71)){cerr<<"bad alphabet "<<Q.size()<<endl;return 3;}
 vector<vector<int>> translations;
 for(auto q:Q){
  vector<int> w;for(int x:entries(q))w.push_back(mapColor(x,P{0,3,1,2}));
  translations.push_back(w);
 }
 array<int,6> L{},T{};
 for(int i=0;i<6;i++){
  auto x=perms[i],a=x,b=x;
  for(int j=0;j<4;j++){a[j]=swapAB[x[j]];b[j]=swapBC[x[j]];}
  L[i]=code(a);T[i]=code(b);
 }
 using Layer=vector<State>;
 array<U,6> start{};start[code(ident)]=start[code(swapBC)]=1;
 Layer S{{start,-1,0}};
 vector<int> expected=is22?vector<int>{10,84,508,2472,9313,28419,59280,76842,66788,36029,13500,4069,1056,148,12,0}:vector<int>{71,691,3097,13208,44802,92611,129341,120135,80114,38037,13814,4153,1069,154,12,0};
 for(int turn=0;turn<16;turn++){
  // Sorted states provide dedup independently of the primary hash layers.
  Layer next;
  if(S.empty())return 4;
  for(auto const&[before,last,run]:S){
   array<U,6>x{};
   for(int c=0;c<6;c++)x[L[c]]=scatter(before[c],leftBits[code(swapAB)]);
   for(int a=0;a<Q.size();a++){
    bool mono=translations[a].size()==1;int r=mono?(last==a?run+1:1):0;
    if(r>2)continue;
    array<U,6> y{},z{};
    for(int d:translations[a])for(int c=0;c<6;c++)y[c]|=scatter(x[c],plusBits[d]);
    for(int c=0;c<6;c++)z[c]=y[c]|scatter(y[T[c]],leftBits[code(swapBC)]);
    if(!mono&&z==before)continue;
    bool pure=false;
    for(int d=0;d<16;d++)if(__builtin_popcount(d)==2){
     bool ok=true;
     for(U h:z)if(!periodic(h,d)){ok=false;break;}
     if(ok){pure=true;break;}
    }
    if(!pure)next.push_back({z,mono?a:-1,r});
   }
  }
  sort(next.begin(),next.end());next.erase(unique(next.begin(),next.end()),next.end());
  if(next.size()!=expected[turn]){cerr<<"different layer "<<turn+1<<" "<<next.size()<<endl;return 5;}
  S=move(next);cout<<turn+1<<" "<<S.size()<<endl;
 }
}
