#define main ignore_main
#include "profiles.cpp"
#undef main
F direct(F const&a,F const&b){
 F f{};each(a,[&](int x){each(b,[&](int y){on(f,L[x]^R[y]);on(f,R[x]^L[y]);});});return f;
}
int sup(F const&f){int s=0;each(f,[&](int x){s|=hi(x)|lo(x);});return s;}
int main(int argc,char**argv){
 assert(argc==2);init();
 ifstream in(argv[1]);int s,n;
 vector<pair<int,F>>fixed[6],var[6];
 while(in>>s>>n){
  F a{};for(int i=0;i<n;i++){int x;in>>x;on(a,x);}
  assert(size(a)==n&&popcount(unsigned(sup(a)))==s);fixed[s].push_back({sup(a),a});
  unordered_set<F,H> Z;
  for(auto &p:actions){
   F b=img(a,p);if(Z.insert(b).second)var[s].push_back({sup(b),b});
  }
 }
 uint64_t trials=0;int mn=1024,nb=0;
 for(int i=1;i<=5;i++)for(int j=i;j<=5;j++)if(i+j>=6){
  int count=0,least=1024;
  for(auto [as,a]:fixed[i])for(auto [bs,b]:var[j])if((as|bs)==63){
   int w=size(direct(a,b));least=min(least,w);++count;
   if(w<32)nb++;
  }
  trials+=count;mn=min(mn,least);cout<<i<<"+"<<j<<" "<<count<<" pairs min "<<least<<endl;
 }
 assert(nb==0&&mn==32);
 cout<<"exact general Kfree minimum32; "<<trials<<" canonical-relative first-full joins\n";
}
