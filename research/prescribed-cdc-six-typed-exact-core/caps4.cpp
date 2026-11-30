#define main profile_main
#include "colour4.cpp"
#undef main
#include <functional>
#include <limits>
struct Rec{int order,leaf,a,b;U ca,cb;};
struct Lit{U f;int S;unordered_map<U,Rec> caps;};
array<array<int,25>,25> upd;
U mergeCap(U x,U y){
 U z=0;for(int i=0;i<7;i++)z|=U(upd[(x>>(5*i))&31][(y>>(5*i))&31])<<(5*i);return z;
}
U leafCap(int i){
 U z=0;for(int j=1;j<=7;j++){int p=j>>i&1;z|=U(5*p+(1-p))<<(5*(j-1));}return z;
}
void costs(){
 for(int a=0;a<25;a++)for(int b=0;b<25;b++){
  int x=a/5,y=a%5,u=b/5,v=b%5;
  upd[a][b]=5*min({4,x+u,1+y+v})+min({4,y+v,1+x+u});
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();costs();
 vector<Lit> V;
 unordered_map<U,int>I;
 ifstream in(argv[1]);U f,p,q;
 while(in>>hex>>f>>p){
  if(!I.emplace(f,V.size()).second)return 3;
  V.push_back({f,support(f),{}});
 }
 if(V.size()>=16384)return 4;
 ifstream src(argv[2]);
 vector<unordered_set<U>>E(V.size());
 vector<int>mono(V.size(),-1);
 uint64_t gen=0,lit=0;
 while(src>>hex>>f>>p>>q){
  ++gen;
  for(auto const&per:perms){
   int a=I.at(image(f,per)),b=I.at(image(p,per)),c=I.at(image(q,per));
   if(a>b)swap(a,b);
   if(E[c].insert(U(a)<<14|b).second)++lit;
  }
 }
 array<int,4>synth;
 for(int i=0;i<4;i++){
  int f=I.at(U(1)<<(i==3?0:1<<i));synth[i]=f;
  V[f].caps[leafCap(i)]={1,i,-1,-1,0,0};
 }
 vector<int> ids(V.size());
 iota(ids.begin(),ids.end(),0);
 sort(ids.begin(),ids.end(),[&](int i,int j){return pair{popcount(V[i].f),V[i].f}<pair{popcount(V[j].f),V[j].f};});
 auto put=[](auto& out,U p,Rec r){
  auto [it,ins]=out.emplace(p,r);if(!ins&&r.order<it->second.order)it->second=r;
 };
 uint64_t all[5]{},products=0,strict=0,monoMoves=0;
 array<tuple<int,int,U>,5>best;
 for(auto&t:best)t={0,-1,0};
 ofstream data(argv[3]);
 for(int k:ids){
  auto &d=V[k];int width=popcount(d.f);
  for(U key:E[k]){
   int a=key>>14,b=key&16383;
   int A=popcount(V[a].f),B=popcount(V[b].f);
   if(A==width||B==width){
    if(a!=k&&b!=k)return 5;
    int x=a==k?b:a;
    auto f=find(synth.begin(),synth.end(),x);if(f==synth.end())return 5;
    int m=f-synth.begin();if(mono[k]!=-1&&mono[k]!=m)return 6;
    mono[k]=m;continue;
   }
   if(A>=width||B>=width)return 7;++strict;
   for(auto const&[x,ra]:V[a].caps)for(auto const&[y,rb]:V[b].caps){
    U z=mergeCap(x,y);++products;
    put(d.caps,z,{ra.order+rb.order+1,-1,a,b,x,y});
   }
  }
  if(d.caps.empty())return 8;
  if(int m=mono[k];m>=0){
   U u=leafCap(m);
   for(int r=0;r<2;r++){
    auto copy=d.caps;
    for(auto const&[x,p]:copy){++monoMoves;put(d.caps,mergeCap(x,u),{p.order+2,-1,k,synth[m],x,u});}
   }
   for(auto const&[x,p]:d.caps){
    U y=mergeCap(x,u);
    if(!d.caps.contains(y)||d.caps.at(y).order>p.order+2)return 9;
   }
  }
  int sz=popcount(unsigned(d.S));all[sz]+=d.caps.size();
  vector<pair<U,int>> rows;
  for(auto const&[x,p]:d.caps){
   rows.emplace_back(x,p.order);
   if(get<0>(best[sz])<p.order)best[sz]={p.order,k,x};
  }
  sort(rows.begin(),rows.end());
  for(auto [x,m]:rows)data<<hex<<d.f<<" "<<x<<dec<<" "<<m<<"\n";
 }
 function<pair<string,int>(int,U)> witness=[&](int k,U x)->pair<string,int>{
  auto r=V[k].caps.at(x);
  if(r.leaf>=0)return {to_string(r.leaf),1};
  auto [a,ma]=witness(r.a,r.ca);auto [b,mb]=witness(r.b,r.cb);
  if(ma+mb+1!=r.order)abort();
  return {"("+a+","+b+")",r.order};
 };
 cout<<"accepted rotation bases "<<gen<<" literal distinct colour recipes "<<lit<<" strict "<<strict<<endl;
 cout<<"caps products "<<products<<" unary relaxations "<<monoMoves<<endl;
 for(int i=1;i<=4;i++){
  auto [bestN,k,u]=best[i];auto [repr,n]=witness(k,u);
  cout<<"size "<<i<<" exact joint states "<<all[i]<<" max min vertices "<<n<<" representative "<<repr<<endl;
 }
}
