#define main base_main
#include "profiles.cpp"
#undef main
using Hist=array<array<int,4>,6>;
int cut=128;
struct Q{F f,rr;int s,n,k;array<int,6>m;};
struct Memo{
 array<F,1024> V;
 explicit Memo(F const&f){
  F a=img(f,L),b=img(a,T);
  for(int y=0;y<1024;y++){
   int t=T[y];
   for(int i=0;i<16;i++)V[y][i]=off(a[i^(y>>6)],y&63)|off(b[i^(t>>6)],t&63);
  }
 }
 F calc(F const&p)const{
  F q{};int z=0;for(int i=0;i<16;i++)for(U u=p[i];u;u&=u-1){
   auto&f=V[64*i+__builtin_ctzll(u)];for(int j=0;j<16;j++)q[j]|=f[j];
   if(++z%4==0&&size(q)>cut)return q;
  }
  return q;
 }
};
const int xL[4]={0,2,1,3},xR[4]={0,3,1,2};
Hist histogram(F const&f){
 Hist H{};each(f,[&](int z){for(int i=0;i<6;i++)H[i][2*(hi(z)>>i&1)+(lo(z)>>i&1)]++;});return H;
}
auto threshold(F const&f){
 Hist H=histogram(f);
 array<array<bool,16>,6> S;
 for(int i=0;i<6;i++)for(int m=0;m<16;m++){
  int n[4]={};for(int a=0;a<4;a++)if(H[i][a])for(int b=0;b<4;b++)if(m>>b&1){
   int z=xL[a]^xR[b],w=xR[a]^xL[b];n[z]=max(n[z],H[i][a]);n[w]=max(n[w],H[i][a]);
  }
  S[i][m]=n[0]+n[1]+n[2]+n[3]<=cut;
 }
 return S;
}
Q rec(F const&f,int s,int n,int k){
 Hist H=histogram(f);array<int,6>m{};
 for(int i=0;i<6;i++)for(int a=0;a<4;a++)if(H[i][a])m[i]|=1<<a;
 return {f,img(f,R),s,n,k,m};
}
int main(int argc,char**argv){
 assert(argc==5);init();cut=stoi(argv[2]);U maxj=stoull(argv[3]);int maxS=stoi(argv[4]);
 vector<Q> K[6],A[6];map<int,vector<Q>> groups;
 ifstream f(argv[1]);int k,n;
 while(f>>k>>n){
  F x{};for(int i=0;i<n;i++){int y;f>>y;on(x,y);}
  int s=(1<<k)-1;K[k].push_back(rec(x,s,n,k));unordered_set<F,H> seen;
  for(int p=0;p<720;p++){
   F y=img(x,actions[p]);if(!seen.insert(y).second)continue;
   int t=0;for(int i=0;i<6;i++)if(s>>i&1)t|=1<<perms[p][i];
   auto q=rec(y,t,n,k);A[k].push_back(q);int tag=0;for(int i=0;i<6;i++)tag|=q.m[i]<<(4*i);
   if(k<5||3*n<=cut)groups[tag].push_back(move(q));
  }
 }
 unordered_set<F,H> have;vector<F>S;
 U nExact=0,skip=0,orb=0,wider=0,period=0;
 auto add=[&](F const&f){
  int n=size(f);if(n>cut){wider++;return;}if(pure(f,n)){period++;return;}
  F x=normalize(f);if(have.insert(x).second)S.push_back(x);
 };
 auto stats=[&](string t){cout<<t<<" exact "<<nExact<<" scalar "<<skip<<" orbit "<<orb<<" states "<<S.size()<<" wide "<<wider<<" periodic "<<period<<endl;};
 auto test=[&](Memo const&M,Q const&b){
  if(nExact==maxj||S.size()==maxS){stats("UNKNOWN");exit(3);}
  nExact++;add(M.calc(b.rr));
 };
 for(int k=1;k<=5;k++)for(int l=k;l<=5;l++)if(k+l>=6){
  for(auto&a:K[k]){
   if(k==5&&3*a.n>cut)continue;
   Memo M(a.f);auto lo=threshold(a.f);
   for(auto&b:A[l])if((a.s|b.s)==63 && !(l==5&&k>1&&3*b.n>cut)){
    orb++;
    bool ok=true;for(int i=0;i<6;i++)if(!lo[i][b.m[i]]){ok=false;break;}
    if(!ok){skip++;continue;}
    test(M,b);
   }
  }
  stats("basal "+to_string(k)+"/"+to_string(l));
 }
 stats("basal all complete");
 for(int i=0;i<S.size();i++){
  F a=S[i];unique_ptr<Memo>M;auto lo=threshold(a);
  if(i%100==0)stats("unary "+to_string(i));
  for(auto &[tag,q]:groups){
   orb+=q.size();bool ok=true;for(int j=0;j<6;j++)if(!lo[j][tag>>(4*j)&15]){ok=false;break;}
   if(!ok){skip+=q.size();continue;}
   if(!M)M=make_unique<Memo>(a);
   for(auto&b:q)test(*M,b);
  }
 }
 stats("COMPLETE");
 sort(S.begin(),S.end());ofstream o("NARROW.out");
 for(auto const&f:S){for(U w:f)o<<hex<<w<<" ";o<<dec<<size(f)<<" "<<dirty(f)<<"\n";}
}
