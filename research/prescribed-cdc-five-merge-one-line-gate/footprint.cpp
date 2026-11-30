#define main producer_main
#include "main.cpp"
#undef main
int main(int argc,char**argv) {
 assert(argc==4);Search<5>S;S.init();using P=Search<5>::P;
 set<int> unsafe;ifstream miss(argv[1]);int i,j,o,w;
 while(miss>>i>>j>>o>>w)unsafe.insert(i),unsafe.insert(j);
 ifstream basis(argv[2]);int m;vector<pair<int,P>> good;
 for(i=0;basis>>dec>>m>>w>>o;){
  P f{};for(auto&z:f)basis>>hex>>z;
  if(m!=31)continue;
  if(!unsafe.contains(i)){
   set<P> orb;for(auto const&v:S.perm)orb.insert(S.image(f,v));
   for(auto const&q:orb)good.push_back({w,q});
  }
  ++i;
 }
 sort(good.begin(),good.end());
 cout<<"safe literal five rows "<<good.size()<<" min width "<<good.front().first<<endl;
 ifstream src(argv[3]);array<U,16>F;
 uint64_t tested=0,solid=0,interesting=0,tests=0;
 map<pair<int,int>,array<uint64_t,2>> widths;
 while(src>>hex>>F[0]) {
  for(int i=1;i<16;i++)src>>F[i];int a,b;src>>dec>>a>>b;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
   vector<int> v;for(int k=0;k<6;k++)if(k!=i&&k!=j)v.push_back(k);
   P E{};
   auto proj=[&](int h){int q=((h>>i)^(h>>j))&1;for(int k=0;k<3;k++)q|=(h>>v[k]&1)<<(k+1);return q;};
   for(int u=0;u<16;u++)for(U B=F[u];B;B&=B-1){
    int x=(u<<6)|countr_zero(B),p=x>>5,l=x&31;
    p|=S.parity(p)<<5;l|=(1^S.parity(l))<<5;
    S.add(E,(proj(p)<<4)|proj(l));
   }
   ++tested;int z=S.count(E);bool h=false;
   for(auto const&[m,K]:good) {
    if(m>z)break;++tests;
    if(S.sub(K,E)){h=true;break;}
   }
   if(h)++solid;else ++interesting;
   ++widths[{a/16,z/16}][h];
  }
 }
 cout<<"proved universal endpoint partner width in typed seed candidates "<<solid<<"/"<<tested
     <<", unresolved "<<interesting<<", "<<tests<<" exact subset probes"<<endl;
 for(auto const&[w,c]:widths)cout<<w.first<<" "<<w.second<<" "<<c[0]<<" "<<c[1]<<endl;
}
