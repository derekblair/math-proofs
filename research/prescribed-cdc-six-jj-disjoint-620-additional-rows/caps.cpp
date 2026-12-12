#include "helpers.cpp"
#include <unordered_map>
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();
 vector<F>X;vector<C> cap;unordered_map<F,int,Hash> id;
 F f;ifstream min(argv[1]);
 while(min>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){id.emplace(f,X.size());X.push_back(f);}cap.resize(X.size());
 vector<int> prefer;for(int i=0;i<X.size();i++)prefer.push_back(i);sort(prefer.begin(),prefer.end(),[&](int i,int j){return pair{-X[i].size(),i}<pair{-X[j].size(),j};});
 uint64_t n=0;ifstream in(argv[2]);C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f)||cabs(f))continue;
  auto found=find_if(prefer.begin(),prefer.end(),[&](int j){return sub(X[j],f);});
  if(found==prefer.end())abort();++n;
  F g=X[*found];
  for(int p=0;p<120;p++){int j=id.at(tr(g,pl[p]));raise(cap[j],cp(c,p));}
 }
 set<array<uint8_t,16>> types;
 int used=0;for(auto c:cap){types.insert(c.a);used+=c.a[0]!=0;}
 cerr<<"original canonical "<<n<<", lower used "<<used<<" / "<<X.size()<<" cap envelope types "<<types.size()<<endl;
 for(auto c:cap){for(auto b:c.a)cout<<unsigned(b)<<" ";cout<<"\n";}
}
