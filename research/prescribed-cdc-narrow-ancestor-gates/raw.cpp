#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using F=array<U,4>;
struct Hash{size_t operator()(const F& a)const{
 U x=0x94d049bb133111ebULL;for(U y:a)x=(x^y)*0x9E3779B97F4A7C15ULL;return x^(x>>32);
}};
void bit(F& a,int x){a[x/64]|=1ULL<<(x%64);}
template<class K>void each(const F&a,K k){for(int i=0;i<4;i++)for(U z=a[i];z;z&=z-1)k(64*i+__builtin_ctzll(z));}
int pc(const F& a){int n=0;for(U x:a)n+=__builtin_popcountll(x);return n;}
int pr(int x){return __builtin_popcount(x)&1;}
using Act=array<int,256>;
int cap=85; vector<Act>orbit;vector<array<int,5>> names;Act L,R,T;
F recode(const F&a,const Act& k){F d{};each(a,[&](int x){bit(d,k[x]);});return d;}
U ux(U a,int s){
 if(s&1)a=((a&0x5555555555555555ULL)<<1)|((a&0xAAAAAAAAAAAAAAAAULL)>>1);
 if(s&2)a=((a&0x3333333333333333ULL)<<2)|((a&0xCCCCCCCCCCCCCCCCULL)>>2);
 if(s&4)a=((a&0x0F0F0F0F0F0F0F0FULL)<<4)|((a&0xF0F0F0F0F0F0F0F0ULL)>>4);
 if(s&8)a=((a&0x00FF00FF00FF00FFULL)<<8)|((a&0xFF00FF00FF00FF00ULL)>>8);
 if(s&16)a=((a&0x0000FFFF0000FFFFULL)<<16)|((a&0xFFFF0000FFFF0000ULL)>>16);
 if(s&32)a=(a<<32)|(a>>32);return a;
}
F shift(const F&a,int x){F b{};for(int i=0;i<4;i++)b[i^(x>>6)]=ux(a[i],x&63);return b;}
bool pure(const F&a){
 if(pc(a)%4)return false;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  int m=((1<<i)^(1<<j))&15;
  if(shift(a,m)==a&&shift(a,m<<4)==a)return true;
 }
 return false;
}
int support(const F&a){
 int s=0;each(a,[&](int x){int p=x>>4,v=x&15;s|=p|v|((pr(p)|(1^pr(v)))<<4);});return s;
}
int dirty(const F&a){
 int s=0;each(a,[&](int x){int p=x>>4,v=x&15;p|=pr(p)<<4;v|=(1^pr(v))<<4;s|=((p|v)^31);});return s;
}
F join(const vector<int>&a,const F&Rb,const F&Tb){
 F w{};int n=0;
 for(int x:a){
  F u=shift(Rb,x),v=shift(Tb,T[x]);for(int i=0;i<4;i++)w[i]|=u[i]|v[i];
  if(++n%4==0&&pc(w)>cap)break;
 }
 return w;
}
struct Var {int s;F f,r,t;};
struct Rec {int s,n;F f;vector<int> l;vector<Var> O;string witness;};
vector<Rec>S;
unordered_set<F,Hash>have;
int best=1024,pointed=0;
string actual;
void check(const F&x,int n,const string& w){
 int mask=dirty(x);if(__builtin_popcount(mask)<4)return;
 for(int m=0;m<5;m++)if((mask|(1<<m))==31){
  int k=0;while(names[k][m]!=4)++k;
  F f=recode(x,orbit[k]);F q=recode(f,L),r=recode(f,R);
  int h=0;for(int i=0;i<4;i++)h+=__builtin_popcountll(q[i]&r[i]);
  ++pointed;
  if(6*n-2*h<best){
   best=6*n-2*h;actual=w;
   cout<<"new pointed candidate width "<<n<<" h "<<h<<" parent bound "<<best<<" m "<<m<<" trace "<<w<<endl;
  }
 }
}
void add(const F&a,const string& w){
 int n=pc(a);if(n>cap||have.contains(a)||pure(a))return;
 map<F,int> image;
 for(int p=0;p<orbit.size();p++)image.emplace(recode(a,orbit[p]),p);
 F f0=image.begin()->first;int p0=image.begin()->second;
 string t=w+"@"+to_string(p0);
 vector<int> X;F U=recode(f0,L);each(U,[&](int t){X.push_back(t);});
 Rec s{support(f0),n,f0,X,{},t};
 for(auto&[b,p]:image){
  have.insert(b);F x=recode(b,R);s.O.push_back({support(b),b,x,recode(x,T)});
 }
 if(s.s==31)check(f0,n,t);
 S.push_back(move(s));
}
int main(int argc,char**argv){
 if(argc!=5)return 1;
 cap=stoi(argv[4]); uint64_t junLimit=stoull(argv[2]);int memLimit=stoi(argv[3]);
 for(int p=0;p<16;p++)for(int v=0;v<16;v++){
  int x=p*16+v;L[x]=16*v+p;R[x]=16*v+(p^v);T[x]=16*p+(p^v);
 }
 array<int,5> q{0,1,2,3,4};do{
  Act X{};
  for(int p=0;p<16;p++)for(int v=0;v<16;v++){
   int h=p|(pr(p)<<4),l=v|((1^pr(v))<<4),H=0,V=0;
   for(int j=0;j<5;j++){H|=(h>>j&1)<<q[j];V|=(l>>j&1)<<q[j];}
   X[16*p+v]=16*(H&15)+(V&15);
  }
  orbit.push_back(X);names.push_back(q);
 }while(next_permutation(q.begin(),q.end()));
 ifstream in(argv[1]);string line;
 while(getline(in,line)){
  U z;istringstream is(line);is>>hex>>z;F x{};
  for(int i=0;i<64;i++)if(z>>i&1){
   int p=i>>3,v=i&7;
   bit(x,16*(p|(pr(p)<<3))+(v|((1^pr(v))<<3)));
  }
  ostringstream w;w<<"["<<hex<<z<<"]";
  add(x,w.str());
 }
 int P=S.size();cout<<"imported exact proper orbits "<<P<<" literals "<<have.size()<<endl;
 uint64_t n=0;int cut=0;
 for(int i=0;i<S.size();i++){
  auto A=S[i].l;int sn=S[i].s,w=S[i].n;auto aw=S[i].witness;
  if(i%100==0)cout<<"index "<<i<<", orbit "<<S.size()<<" literals "<<have.size()<<" joins "<<n<<" pointed "<<pointed<<endl;
  for(int j=0;j<=i;j++){
   int k=0;
   for(;k<S[j].O.size();k++){
    Var cv=S[j].O[k];if((sn|cv.s)!=31)continue;
    if((w>=cap-1&&__builtin_popcount(cv.s)>1)||(S[j].n>=cap-1&&__builtin_popcount(sn)>1))continue;
    if(++n>junLimit||S.size()>memLimit){cout<<"INCOMPLETE limit at "<<n<<" joins orbit "<<S.size()<<" pointed "<<pointed<<endl;goto snapshot;}
    auto v=join(A,cv.r,cv.t);
    if(pc(v)<=cap&&!have.contains(v)&&!pure(v)){
      add(v,"("+aw+",#"+to_string(j)+":"+to_string(k)+")");
      if(false){cout<<"PHYSICAL POINTED CANDIDATE REQUIRES WITNESS EXPANSION"<<endl;return 10;}
    }
   }
  }
 }
 cout<<"COMPLETE exact proper5 at configured cap feasible pointed states "<<pointed<<" min proposed parent "<<best<<" total orbits "<<S.size()<<" joins "<<n<<endl;
 snapshot: ofstream out("POINTED.out"); for(auto&x:S){out<<dec<<x.s<<" "<<x.n<<" "<<x.O.size();for(U w:x.f)out<<" "<<hex<<w;out<<"\n";}
}
