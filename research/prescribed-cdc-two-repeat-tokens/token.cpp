#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
template<int K> struct Search{
 static constexpr int R=K-1,N=1<<(2*R),W=(N+63)/64,LO=(1<<R)-1,SM=(1<<K)-1;
 using P=array<U,W>;
 struct Var{P f;int s;string witness;};
 struct Rec{P f,l,r;vector<Var> orb;int s,n;bool live=true;string witness;};
 vector<array<int,N>> perm;vector<array<int,K>> labs;
 vector<Rec> a;
 array<vector<pair<int,int>>,1<<K> bucket;
 array<int,N> L{},C{},T{},supp{};
 uint64_t trials=0,newProfiles=0;
 uint64_t limit=1000000,joinLimit=UINT64_MAX;
 bool canStop=false,comb=false;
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
 void push(P const& x,int s,string witness){
  int n=count(x);
  if((comb&&s==SM&&n>512)||dominated(x,s,n)||pure(x,s))return;
  map<P,string> orbit;
  int c=0;P min=x;
  for(int j=0;j<perm.size();j++){
   P z=image(x,perm[j]);
   if(!orbit.contains(z)){
     string w=witness;
     for(char& c:w)if(c>='0'&&c<'0'+K)c=char('0'+labs[j][c-'0']);
     orbit.emplace(z,move(w));
   }
   if(z<min){min=z;c=j;}
  }
  for(char &x:witness)if(x>='0'&&x<'0'+K)x=char('0'+labs[c][x-'0']);
  for(auto [i,j]:bucket[s])if(a[i].live&&a[i].n>=n&&sub(x,a[i].orb[j].f))a[i].live=false;
  int i=a.size();
  Rec y{min,image(min,L),image(min,C),{},support(min),n,true,move(witness)};
  for(auto const&[f,t]:orbit)y.orb.push_back({f,support(f),t});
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
   if(Pm[0]>1 || Pm[1]>1)continue;
   auto act=[&](int x){int y=0;for(int j=0;j<K;j++)if(x>>j&1)y|=1<<Pm[j];return y&LO;};
   array<int,N> B{};
   for(int p=0;p<=LO;p++)for(int v=0;v<=LO;v++)
    B[(p<<R)|v]=(act(p|(parity(p)<<R))<<R)|act(v|((1^parity(v))<<R));
   perm.push_back(B);labs.push_back(Pm);
  }while(next_permutation(Pm.begin(),Pm.end()));
  for(int j=0;j<6;j++){P leaf{};add(leaf,(1<<j)&LO);push(leaf,1<<j,to_string(j));}
 }
 void preseed(){
  if constexpr(K==6){
   array<map<P,string>,64> D;
   for(int j=0;j<6;j++){P f{};add(f,(1<<j)&LO);D[1<<j][f]=to_string(j);}
   for(int s=1;s<64;s++)if(__builtin_popcount(s)>1){
    for(int p=(s-1)&s;p;p=(p-1)&s){
     int q=s^p;if(p<q)continue;
     for(auto&[x,tx]:D[p])for(auto&[y,ty]:D[q])
      D[s].emplace(fork(image(x,L),image(y,C),count(x)<=count(y)),"("+tx+","+ty+")");
    }
   }
   for(auto&[f,t]:D[63])push(f,63,t);
   cout<<"initial literals "<<D[63].size()<<" ";stats();
  }
 }
 void solve(){
  init();if(comb)preseed();
  for(int i=0;i<a.size();i++){
   if(i%100==0){cout<<"index "<<i<<" ";stats();}
   if(!a[i].live)continue;
   P F=a[i].l;int sup=a[i].s,n=a[i].n;
   for(int j=0;j<=i&&a[i].live;j++){
    if(!a[j].live)continue;
    auto V=a[j].orb;
    for(auto const& v:V){
     if(!a[i].live||!a[j].live)break;
     if((sup&v.s)&~3)continue;
     ++trials;if(trials>joinLimit||a.size()>limit){cout<<"RESOURCE STOP ";stats();return;}
     P Q=image(v.f,C);
     P x=fork(F,Q,n<=a[j].n);push(x,sup|v.s,"("+a[i].witness+","+v.witness+")");
    }
   }
  }
  cout<<"COMPLETE ";stats();
  ifstream check("BASIS.out");if(check.good()){cerr<<"BASIS.out already exists\n";return;}
  ofstream o("BASIS.out");
  for(auto const&x:a)if(x.live){
   o<<dec<<x.s<<" "<<x.n<<" "<<x.orb.size()<<" ";for(auto w:x.f)o<<hex<<w<<" ";o<<x.witness<<"\n";
  }
  o.close();

 cout<<"token grammar basis exported; terminal predicate separate"<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 1;
 Search<6>s;s.comb=true;s.joinLimit=stoull(argv[1]);s.limit=12000;s.solve();
}
