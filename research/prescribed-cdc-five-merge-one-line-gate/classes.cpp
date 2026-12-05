#define main producer_main
#include "main.cpp"
#undef main
int main(int argc, char **argv) {
 Search<5> S;S.init();if(argc!=2)return 2;
 ifstream src(argv[1]);
 using P=Search<5>::P;
 vector<P> A,B;vector<int> idx;
 int mask,n,orbit;
 while(src>>dec>>mask>>n>>orbit){
  P f{}; for(auto&w:f)src>>hex>>w;
  if(mask!=31)continue;
  int i=A.size();A.push_back(f);
  set<P> u;for(auto const&p:S.perm)u.insert(S.image(f,p));
  for(auto const&g:u){B.push_back(S.image(g,S.C));idx.push_back(i);}
 }
 vector<int> misses(A.size());
 uint64_t tests=0,bad=0;
 int maxRaw=0;
 map<pair<int,int>,int> widths;
 ofstream out("BAD.tsv");
 for(int i=0;i<A.size();i++){
  auto l=S.image(A[i],S.L);int a=S.count(l);
  for(int j=0;j<B.size();j++){
   ++tests;
   auto const&r=B[j];int b=S.count(r);
   if(a+b>256)continue;
   P z=S.fork(l,r,a<=b);int w=S.count(z);
   if(w<256){
    ++bad;++misses[i];++misses[idx[j]];
    ++widths[{min(a,b),max(a,b)}];
    maxRaw=max({maxRaw,a,b});out<<i<<" "<<idx[j]<<" "<<j<<" "<<w<<"\n";
   }
  }
 }
 cout<<"relative pairs "<<tests<<" nonfull "<<bad<<" active rows "<<count_if(misses.begin(),misses.end(),[](int x){return x>0;})<<" max participating row width "<<maxRaw<<endl;
 for(int i=0;i<A.size();i++)cout<<i<<" "<<S.count(A[i])<<" "<<misses[i]<<"\n";
}
