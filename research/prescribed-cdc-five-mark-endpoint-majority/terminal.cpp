#define main producer_main
#include "main.cpp"
#undef main
int main(int argc, char **argv) {
 Search<5> S;S.init();if(argc!=2)return 2;
 ifstream fi(argv[1]);
 using P=Search<5>::P;
 vector<P> A;
 string s;
 int mask,n,orbit;
 while (fi>>dec>>mask>>n>>orbit) {
  P f{};for(auto &w:f)fi>>hex>>w;
  if(mask==31)A.push_back(f);
 }
 std::set<P> B;
 for (auto &a:A) for(auto &p:S.perm) B.insert(S.image(a,p));
 vector<P>L,R;
 for(auto&a:A)L.push_back(S.image(a,S.L));
 for(auto&b:B)R.push_back(S.image(b,S.C));
 int mn=256;
 uint64_t nterm=0,small=0;
 map<int,uint64_t> counts;
 for(auto&l:L)for(auto&r:R){
  auto f=S.fork(l,r,S.count(l)<=S.count(r));
  auto w=S.count(f);mn=min(mn,w);nterm++;counts[w]++;small+=(w<=128);
 }
 cout<<"orbits "<<A.size()<<" placements "<<B.size()<<" exact joins "<<nterm<<" min "<<mn<<" <=128 "<<small<<endl;
 for(auto [n,c]:counts)cout<<n<<":"<<c<<" ";cout<<endl;
}
