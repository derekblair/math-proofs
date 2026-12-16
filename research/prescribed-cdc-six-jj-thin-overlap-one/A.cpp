#include "helpers.cpp"
#include <unordered_set>
struct D{F a,b;auto operator<=>(D const&)const=default;};
int sg[256];
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();
 set<F>S;vector<F>A;
 ifstream in(argv[1]);F f;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;}
  if(support(f)!=31||hats(f)||cabs(f))continue;
  if(S.insert(f).second)A.push_back(f);
  for(int p=1;p<120;p++)S.insert(tr(f,pl[p]));
 }
 auto subset=[](F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;};
 sort(A.begin(),A.end(),[](F a,F b){return pair{a.size(),a}<pair{b.size(),b};});
 set<F> minL;vector<F>M;
 for(auto f:A){
  bool dominated=false;for(auto g:minL)if(subset(g,f)){dominated=true;break;}
  if(dominated)continue;M.push_back(f);
  for(int p=0;p<120;p++)minL.insert(tr(f,pl[p]));
 }
 for(int i=0;i<256;i++)sg[i]=((i>>4)^(i&15))*16+(i&15);
 set<D> out;
 size_t n=0;
 for(auto a:M)for(auto b:minL){
  auto f=conv(a,b),g=conv(a,tr(b,sg));
  if(f==full&&g==full)continue;
  out.insert({f,g});
 }
 cerr<<"common omitted pair cap-free lower input "<<M.size()<<" x "<<minL.size()<<"; nonboth-full "<<out.size()<<endl;
 for(auto t:out){for(U w:t.a.b)cout<<hex<<w<<" ";for(U w:t.b.b)cout<<hex<<w<<" ";cout<<dec<<t.a.size()<<" "<<t.b.size()<<endl;}
}
