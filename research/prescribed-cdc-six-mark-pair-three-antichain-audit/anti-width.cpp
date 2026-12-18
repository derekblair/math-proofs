#include <map>
#define main cap_validation_main
#include "tri_check.cpp"
#undef main
using Key=array<uint8_t,12>;
using Rows=vector<F>;
using Table=map<Key,Rows>;
using Action=array<uint16_t,1024>;
Key key(C const&c){
 Key a;for(int i=0;i<6;i++){a[i]=c[1<<i];a[6+i]=c[63^(1<<i)];}return a;
}
bool subset2(F const&a,F const&b){
 for(int i=0;i<16;i++) if(a[i]&~b[i])return false;return true;
}
bool meet2(F const&a,F const&b){
 for(int i=0;i<16;i++) if(a[i]&b[i])return true;return false;
}
Table antichains(char const*file){
 Table R;
 ifstream in(file,ios::binary); Node s;
 while(in.read((char*)&s,sizeof s))R[key(s.cuts)].push_back(s.colors);
 assert(in.gcount()==0);
 for(auto&[k,v]:R){
  sort(v.begin(),v.end(),[](auto&a,auto&b){return pair{count(a),a}<pair{count(b),b};});
  v.erase(unique(v.begin(),v.end()),v.end());
  Rows minimal;
  for(auto& f:v)if(!any_of(minimal.begin(),minimal.end(),[&](auto&g){return subset2(g,f);}))minimal.push_back(f);
  v.swap(minimal);
 }
 return R;
}
F img2(F const&f,Action const&p){
 F a{};take(f,[&](int n){put(a,p[n]);});return a;
}
bool meetperm(F const&a,F const&b,Action const&q){
 for(int i=0;i<16;i++)for(U w=b[i];w;w&=w-1)
  if(at(a,q[64*i+countr_zero(w)]))return true;
 return false;
}
struct Group{Key key;F core;Rows v;vector<int> size;};
vector<Group> entries(Table t){
 vector<Group> v;
 for(auto&[k,g]:t){
  F s=g[0];for(auto& f:g)for(int i=0;i<16;i++)s[i]&=f[i];
  vector<int> SZ;for(auto& f:g)SZ.push_back(count(f));
  v.push_back({k,s,move(g),move(SZ)});
 }
 return v;
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);
 init();
 vector<pair<Word,Action>> perm;
 Word p{0,1,2,3,4,5};
 do{
  Action w;
  for(int n=0;n<1024;n++){
   Word t;for(int i=0;i<6;i++)t[p[i]]=decoder[n][i];
   w[n]=code(t);
  }
  perm.emplace_back(p,w);
 }while(next_permutation(p.begin(),p.end()));
 auto R=entries(antichains(argv[1]));
 auto L=argc==3?entries(antichains(argv[2])):R;
 uint64_t blocks=0,direct=0;
 for(auto& x:L)for(auto& y:R){
  if(argc==2&&y.key<x.key)continue;
  if(x.size[0]+y.size[0]>1024)continue;
  unsigned ok[6]{};
  for(int j=0;j<6;j++)for(int i=0;i<6;i++)
   if(x.key[i]+y.key[j]>=4&&x.key[6+i]+y.key[6+j]>=4)ok[j]|=1<<i;
  if(find(ok,ok+6,0u)!=ok+6)continue;
  for(auto&[p,map]:perm){
   if(!(ok[0]>>p[0]&ok[1]>>p[1]&ok[2]>>p[2]&ok[3]>>p[3]&ok[4]>>p[4]&ok[5]>>p[5]&1))continue;
   ++blocks;
   if(meetperm(x.core,y.core,map))continue;
   for(size_t i=0;i<x.v.size()&&x.size[i]+y.size[0]<=1024;i++){
    auto const& f=x.v[i];
    if(meetperm(f,y.core,map))continue;
    for(size_t j=0;j<y.v.size()&&x.size[i]+y.size[j]<=1024;j++){
     ++direct;
     if(!meetperm(f,y.v[j],map)){cerr<<"DISJOINT "<<blocks<<' '<<direct<<endl;return 2;}
    }
   }

  }
 }
 cout<<"Antichains mode "<<(argc-2)<<" placements "<<blocks<<" direct pairs "<<direct<<endl;
}
