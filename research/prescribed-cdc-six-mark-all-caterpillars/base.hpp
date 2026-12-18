#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using F=array<U,16>;
using P=array<int,6>;using Map=array<uint16_t,1024>;
struct H{size_t operator()(F const&f)const{U x=13;for(U a:f)x=(x^a)*0x9e3779b97f4a7c15ULL;return x^(x>>41);}};
void on(F&f,int x){f[x>>6]|=U(1)<<(x&63);}
template<class G>void each(F const&f,G g){for(int a=0;a<16;a++)for(U c=f[a];c;c&=c-1)g(64*a+__builtin_ctzll(c));}
int size(F const&f){int n=0;for(U a:f)n+=__builtin_popcountll(a);return n;}
int parity(int n){return __builtin_popcount(n)&1;}
int hi(int a){return (a>>5)|(parity(a>>5)<<5);}
int lo(int a){return (a&31)|((1^parity(a&31))<<5);}
F img(F const&f,Map const& m){F t{};each(f,[&](int x){on(t,m[x]);});return t;}
U off(U f,int j){
 if(j&1)f=((f&0x5555555555555555ull)<<1)|((f>>1)&0x5555555555555555ull);
 if(j&2)f=((f&0x3333333333333333ull)<<2)|((f>>2)&0x3333333333333333ull);
 if(j&4)f=((f&0x0f0f0f0f0f0f0f0full)<<4)|((f>>4)&0x0f0f0f0f0f0f0f0full);
 if(j&8)f=((f&0x00ff00ff00ff00ffull)<<8)|((f>>8)&0x00ff00ff00ff00ffull);
 if(j&16)f=((f&0x0000ffff0000ffffull)<<16)|((f>>16)&0x0000ffff0000ffffull);
 if(j&32)f=(f<<32)|(f>>32);return f;
}
bool stable(F const&f,int d){
 for(int i=0;i<16;i++)if(f[i^(d>>6)]!=off(f[i],d&63))return false;
 return true;
}
bool pure(F const&f,int n){
 if(n%4)return false;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){int d=((1<<i)^(1<<j))&31;if(stable(f,d)&&stable(f,d<<5))return true;}
 return false;
}
uint64_t trials=0; Map L,R,T; vector<P> perms; vector<Map> actions;
vector<vector<int>> allPerms[7]; map<P,int> pidx;
void init(){
 P p{0,1,2,3,4,5};do{
  Map M{};for(int a=0;a<1024;a++){
   int h=hi(a),l=lo(a),u=0,v=0;
   for(int i=0;i<6;i++){u|=(h>>i&1)<<p[i];v|=(l>>i&1)<<p[i];}
   M[a]=32*(u&31)+(v&31);
   L[a]=32*(a&31)+(a>>5); R[a]=32*(a&31)+((a>>5)^(a&31)); T[a]=32*(a>>5)+((a>>5)^(a&31));
  } pidx[p]=perms.size();perms.push_back(p);actions.push_back(M);
 }while(next_permutation(p.begin(),p.end()));
}
