#define ZERO_H_LIBRARY
#include "zero_h.cpp"
#include <set>

struct Raw{F f;C c;};
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();
 vector<Raw> R;F f;C c;ifstream in(argv[1]);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int n;if(!(in>>n)||n<1||n>=18)return 3;c.a[j]=n;}
  if(support(f)==31&&!hats(f)&&!cabs(f))R.push_back({f,c});
 }
 if(R.size()!=3257)return 4;
 sort(R.begin(),R.end(),[](Raw a,Raw b){return pair{a.f.size(),a.f}<pair{b.f.size(),b.f};});
 set<F>M;
 for(auto [f,c]:R){
  if(any_of(M.begin(),M.end(),[&](F g){return sub(g,f);}))continue;
  for(int p=0;p<120;p++)M.insert(tr(f,pl[p]));
 }
 if(M.size()!=17595)return 5;
 vector<F>X(M.begin(),M.end());vector<C>cap(X.size());unordered_map<F,int,Hash>id;
 ofstream low(argv[2]),caps(argv[3]);
 for(int i=0;i<X.size();i++){
  id.emplace(X[i],i);
  for(U w:X[i].b)low<<hex<<w<<" ";low<<dec<<"\n";
 }
 vector<int> order;
 for(int i=0;i<X.size();i++)order.push_back(i);
 sort(order.begin(),order.end(),[&](int i,int j){return pair{-X[i].size(),i}<pair{-X[j].size(),j};});
 for(auto [f,c]:R){
  auto i=find_if(order.begin(),order.end(),[&](int j){return sub(X[j],f);});
  if(i==order.end())return 6;
  F g=X[*i];
  for(int p=0;p<120;p++)raise(cap[id.at(tr(g,pl[p]))],cp(c,p));
 }
 for(auto c:cap){for(auto b:c.a)caps<<unsigned(b)<<" ";caps<<"\n";}
}
