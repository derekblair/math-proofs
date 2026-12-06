#define main base_main
#include "search.cpp"
#undef main
struct PairHist{array<uint16_t,16> h;};
using Hist=array<uint16_t,4>;
struct Row{
 F f,b;
 int n,d;
 array<Hist,6> one;
 array<array<int,6>,6> pair_key;
};
vector<PairHist> hh;
map<array<uint16_t,16>,int> idx2;
const int l[4]={0,2,1,3},r[4]={0,3,1,2};
int rec2(int x,bool side){auto A=side?r:l;return 4*A[x>>2]+A[x&3];}
template<int K,class V>bool lower(V const &X,V const &Y){
 uint16_t m[K]{};
 for(int i=0;i<K;i++)if(X[i])for(int j=0;j<K;j++)if(Y[j]){
  int a,b;if constexpr(K==4){a=l[i]^r[j];b=r[i]^l[j];}
  else {a=rec2(i,false)^rec2(j,true);b=rec2(i,true)^rec2(j,false);}
  auto v=max(X[i],Y[j]);m[a]=max(m[a],v);m[b]=max(m[b],v);
 }
 int s=accumulate(m,m+K,0);
 return s<=256;
}
struct Memo {
 array<F,1024> affine;
 explicit Memo(F const&a){
  F b=img(a,L),bt=img(b,T);
  for(int y=0;y<1024;y++){
   int t=T[y];
   for(int j=0;j<16;j++)affine[y][j]=off(b[j^(y>>6)],y&63)|off(bt[j^(t>>6)],t&63);
  }
 }
 F join(F const&Y) const {
  F C{};int n=0;
  for(int k=0;k<16;k++)for(U z=Y[k];z;z&=z-1){
   auto const&V=affine[64*k+__builtin_ctzll(z)];for(int j=0;j<16;j++)C[j]|=V[j];
   if(++n%4==0&&size(C)>256)return C;
  }
  return C;
 }
};
bool kfit(int a,int b){
 for(int i=0,h=1;i<=4;i++,h*=2){
  int x=max((a+h-1)/h,10-i),y=max((b+h-1)/h,10-i);
  if((x+y-1)*h<=256)return true;
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==7);init();
 int low=stoi(argv[2]),hi=stoi(argv[3]),maxN=stoi(argv[4]);U all=stoull(argv[5]),exactLimit=stoull(argv[6]);
 vector<Row>S;ifstream in(argv[1]);F f{};int n,d;
 while(in>>hex>>f[0]){
  for(int i=1;i<16;i++)in>>f[i];in>>dec>>n>>d;assert(n==size(f)&&d==dirty(f)&&n>=32&&d!=63);
  if(n>maxN)continue;
  Row x{f,img(f,R),n,d,{},{}};
  array<array<array<uint16_t,16>,6>,6> weights{};
  each(f,[&](int q){
   int a=::hi(q),b=lo(q);int c[6];
   for(int i=0;i<6;i++){c[i]=2*(a>>i&1)+(b>>i&1);x.one[i][c[i]]++;}
   for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j)weights[i][j][4*c[i]+c[j]]++;
  });
  for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j){
   auto const&z=weights[i][j];auto [it,add]=idx2.try_emplace(z,hh.size());
   if(add)hh.push_back({z});x.pair_key[i][j]=it->second;
  }
  S.push_back(move(x));
 }
 stable_sort(S.begin(),S.end(),[](auto const&a,auto const&b){return tie(a.n,a.f)<tie(b.n,b.f);});
 if(hi<0)hi=S.size();assert(0<=low&&low<=hi&&hi<=S.size());
 U outer=0,sc=0,p2=0,ex=0,cut=0,pureN=0,slot=0;
 vector<array<int8_t,256>> unused;
 cout<<"root profiles "<<S.size()<<" two-coordinate histogram classes "<<hh.size()<<" left range "<<low<<":"<<hi<<endl;
 auto report=[&](string st,int i,int j){
  cout<<st<<" left "<<i<<" right "<<j<<" width admissible orbits "<<outer<<" scalar graph dead "<<sc
      <<" pair graph dead "<<p2<<" two-cut lookups "<<slot<<" exact "<<ex<<" within "<<cut<<" pure "<<pureN<<endl;
 };
 for(int i=low;i<hi;i++){
  if(i%100==0)report("progress",i,-1);
  Row const&a=S[i];unordered_map<U,bool> lowerCache;unique_ptr<Memo> memo;
  for(int j=i;j<S.size();j++){
   Row const&b=S[j];
   if(a.n+b.n>272)break;if(!kfit(a.n,b.n))continue;
   if(outer==all||ex>=exactLimit){report("UNKNOWN",i,j);return 3;}++outer;
   array<int,6> p{};bool clear=false;
   for(int x=0;x<6;x++){for(int y=0;y<6;y++)if(lower<4>(a.one[x],b.one[y]))p[x]|=1<<y;if(!p[x])clear=true;}
   if(clear){++sc;continue;}
   array<int,6> order{0,1,2,3,4,5};
   sort(order.begin(),order.end(),[&](int x,int y){return pair{__builtin_popcount(p[x]),x}<pair{__builtin_popcount(p[y]),y};});
   P perm{};
   bool live=false;
   auto go=[&](auto const&self,int k,int used)->void{
    if(k==6){
     live=true;++ex;if(!memo)memo=make_unique<Memo>(a.f);
     F q=img(b.b,actions[pidx.at(perm)]),z=memo->join(q);int w=size(z);
     if(w>256)return;
     ++cut;assert(dirty(z)==63);
     if(pure(z,w)){++pureN;return;}
     report("FOUND KFREE FULL/FULL",i,j);cout<<"output width "<<w<<" perm ";for(int t:perm)cout<<t;cout<<endl;
     for(auto&f:{a.f,b.f,z}){for(U u:f)cout<<hex<<u<<" ";cout<<endl;}exit(42);
    }
    int x=order[k];
    for(unsigned s=p[x]&~used;s;s&=s-1){
     int y=__builtin_ctz(s);perm[y]=x;bool ok=true;
     for(int h=0;h<6;h++)if(used>>h&1){
      int c=a.pair_key[x][perm[h]],e=b.pair_key[y][h];U key=(U(c)<<32)|e;
      auto [it,born]=lowerCache.try_emplace(key,false);++slot;
      if(born)it->second=lower<16>(hh[c].h,hh[e].h);
      if(!it->second){ok=false;break;}
     }
     if(ok)self(self,k+1,used|(1<<y));
    }
   };
   go(go,0,0);
   if(!live)++p2;
  }
 }
 report("COMPLETE FIRST FULL/FULL SHARD",hi,-1);
}
