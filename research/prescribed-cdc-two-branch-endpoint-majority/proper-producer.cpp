#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
template<int K> struct Search{
 static constexpr int R=K-1,N=1<<(2*R),W=(N+63)/64,LO=(1<<R)-1,SM=(1<<K)-1;
 using P=array<U,W>;
 struct Var{P f;int s;string w;};
 struct Rec{P f,l,r;vector<Var> orb;int s,n;bool live=true;string w;};
 vector<array<int,N>> perm;vector<array<int,K>> lab;
 vector<Rec> a;
 array<vector<pair<int,int>>,1<<K> bucket;
 array<int,N> L{},C{},T{},supp{};
 uint64_t trials=0,newProfiles=0;
 uint64_t limit=1000000,joinLimit=UINT64_MAX;
 bool canStop=false;
 static void add(P& p,int j){p[j>>6]|=1ULL<<(j&63);}
 static int count(const P& x){int z=0;for(auto w:x)z+=__builtin_popcountll(w);return z;}
 template<class F> static void each(const P& x,F op){for(int j=0;j<W;j++)for(U z=x[j];z;z&=z-1)op(64*j+__builtin_ctzll(z));}
 static int parity(int n){return __builtin_popcount(unsigned(n))&1;}
 static bool sub(P const&x,P const&y){for(int i=0;i<W;i++)if(x[i]&~y[i])return false;return true;}
 static P image(P const&x,const array<int,N>&t){P z{};each(x,[&](int q){add(z,t[q]);});return z;}
 static U inshift(U a,int s){
  if(s&1)a=((a&0x5555555555555555ULL)<<1)|((a&0xAAAAAAAAAAAAAAAAULL)>>1);
  if(s&2)a=((a&0x3333333333333333ULL)<<2)|((a&0xCCCCCCCCCCCCCCCCULL)>>2);
  if(s&4)a=((a&0x0F0F0F0F0F0F0F0FULL)<<4)|((a&0xF0F0F0F0F0F0F0F0ULL)>>4);
  if(s&8)a=((a&0x00FF00FF00FF00FFULL)<<8)|((a&0xFF00FF00FF00FF00ULL)>>8);
  if(s&16)a=((a&0x0000FFFF0000FFFFULL)<<16)|((a&0xFFFF0000FFFF0000ULL)>>16);
  if(s&32)a=(a<<32)|(a>>32);return a;
 }
 static P shift(P const& x,int d){P y;for(int k=0;k<W;k++)y[k^(d>>6)]=inshift(x[k],d&63);return y;}
 static P xorSum(P const&x,P const&y){
  P q{};each(x,[&](int d){auto a=shift(y,d);for(int k=0;k<W;k++)q[k]|=a[k];});return q;
 }
 P fork(P const& a,P const& b,bool leftSmall){
  P z=leftSmall?xorSum(a,b):xorSum(b,a);
  P q=image(z,T);for(int k=0;k<W;k++)z[k]|=q[k];return z;
 }
 bool pure(P const& x,int s){
  for(int i=0;i<K;i++)if(s>>i&1)for(int j=i+1;j<K;j++)if(s>>j&1){
   int d=((1<<i)^(1<<j))&LO;
   if(shift(x,d)==x&&shift(x,d<<R)==x)return true;
  }return false;
 }
 int support(const P& p){int r=0;each(p,[&](int i){r|=supp[i];});return r;}
 bool dominated(P const& x,int s,int n){
  for(auto [i,j]:bucket[s])if(a[i].live&&a[i].n<=n&&sub(a[i].orb[j].f,x))return true;
  return false;
 }
 void push(P const& x,int s,string const& witness){
  int n=count(x);
  if(dominated(x,s,n)||pure(x,s))return;
  map<P,string> orbit;
  for(int k=0;k<perm.size();k++){
   string w=witness;for(char& c:w)if(c>='0'&&c<'0'+K)c='0'+lab[k][c-'0'];
   orbit.try_emplace(image(x,perm[k]),move(w));
  }
  P min=orbit.begin()->first;
  for(auto [i,j]:bucket[s])if(a[i].live&&a[i].n>=n&&sub(x,a[i].orb[j].f))a[i].live=false;
  int i=a.size();
  Rec y{min,image(min,L),image(min,C),{},support(min),n,true,orbit.begin()->second};
  for(auto const&[f,w]:orbit)y.orb.push_back({f,support(f),w});
  a.push_back(move(y));
  for(int j=0;j<a[i].orb.size();j++)bucket[a[i].orb[j].s].emplace_back(i,j);
  ++newProfiles;
 }
 void stats(){
  array<uint64_t,K+1> b{},c{};
  for(auto&o:a)if(o.live){int t=__builtin_popcount(unsigned(o.s));++b[t];c[t]+=o.orb.size();}
  cout<<"trials "<<trials<<" historical "<<a.size()<<" live orbit/literal ";
  for(int j=1;j<=K;j++)cout<<b[j]<<"/"<<c[j]<<" ";cout<<endl;
 }
 void init(){
  for(int p=0;p<=LO;p++)for(int v=0;v<=LO;v++){
   int q=(p<<R)|v;
   L[q]=(v<<R)|p;C[q]=(v<<R)|(p^v);T[q]=(p<<R)|(p^v);
   supp[q]=p|v|((parity(p)|(1^parity(v)))<<R);
  }
  array<int,K> Pm{};iota(Pm.begin(),Pm.end(),0);
  do{
   auto act=[&](int x){int y=0;for(int j=0;j<K;j++)if(x>>j&1)y|=1<<Pm[j];return y&LO;};
   array<int,N> B{};
   for(int p=0;p<=LO;p++)for(int v=0;v<=LO;v++)
    B[(p<<R)|v]=(act(p|(parity(p)<<R))<<R)|act(v|((1^parity(v))<<R));
   perm.push_back(B);lab.push_back(Pm);
  }while(next_permutation(Pm.begin(),Pm.end()));
  P leaf{};add(leaf,1);push(leaf,1,"0");
 }
 void solve(){
  init();
  for(int i=0;i<a.size();i++){
   if(i%100==0){cout<<"index "<<i<<" ";stats();}
   if(!a[i].live)continue;
   P F=a[i].l;int sup=a[i].s,n=a[i].n;
   for(int j=0;j<=i&&a[i].live;j++){
    if(!a[j].live)continue;
    auto V=a[j].orb;
    for(auto const& v:V){
     if(!a[i].live||!a[j].live)break;
     ++trials;if(trials>joinLimit||a.size()>limit){cout<<"RESOURCE STOP ";stats();return;}
     P Q=image(v.f,C);
     P x=fork(F,Q,n<=a[j].n);push(x,sup|v.s,"("+a[i].w+","+v.w+")");
    }
   }
  }
  cout<<"COMPLETE ";stats();
  ifstream check("BASIS.out");if(check.good()){cerr<<"BASIS.out already exists\n";return;}
  ofstream o("BASIS.out"), witness("WITNESSES.txt");
  for(auto const&x:a)if(x.live){
   witness<<x.w<<"\n";
   o<<dec<<x.s<<" "<<x.n<<" "<<x.orb.size()<<" ";for(auto w:x.f)o<<hex<<w<<" ";o<<"\n";
  }

 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 if(string(argv[1])=="5"){Search<5>s;s.joinLimit=stoull(argv[2]);s.limit=stoull(argv[3]);s.solve();}
 else if(string(argv[1])=="6"){Search<6>s;s.joinLimit=stoull(argv[2]);s.limit=stoull(argv[3]);s.solve();}
 else return 3;
}
