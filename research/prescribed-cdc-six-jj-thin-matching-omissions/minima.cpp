#include "helpers.cpp"
struct K{F f;array<int,3>c;auto operator<=>(K const&)const=default;};
bool sub(F x,F y){for(int i=0;i<4;i++)if(x.b[i]&~y.b[i])return false;return true;}
int Dom[18][18]{};
auto minima(set<K> const& in){
 vector<K> S(in.begin(),in.end()),M;
 sort(S.begin(),S.end(),[](K const&a,K const&b){
  auto rank=[](K const&q){int r=0;for(int j:q.c)for(int i=1;i<18;i++)r+=Dom[j][i];return r;};
  return tuple{a.f.size(),-rank(a),a}<tuple{b.f.size(),-rank(b),b};});
 for(auto const&x:S){
  bool ok=true;
  for(auto const&y:M)if(Dom[y.c[0]][x.c[0]]&&Dom[y.c[1]][x.c[1]]&&Dom[y.c[2]][x.c[2]]&&sub(y.f,x.f)){ok=false;break;}
  if(ok)M.push_back(x);
 }
 return M;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();
 for(int a=1;a<18;a++)for(int b=1;b<18;b++){
  bool ok=true;eachPair(masks[b],[&](int x,int y){
   bool yes=false;eachPair(masks[a],[&](int u,int v){yes|=u>=x&&v>=y;});ok&=yes;
  });Dom[a][b]=ok;
 }
 int m=atoi(argv[2]);set<K>S;
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f)||cabs(f))continue;
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);int p=get(cg,1),q=m==2?get(cg,2):2,r=m==2?get(cg,3):2;
   S.insert({g,{p,q,r}});
  }
 }
 auto M=minima(S);
 cerr<<"from "<<S.size()<<" lower "<<M.size()<<endl;
 for(auto a:M){
  cout<<a.f.size();
  for(U w:a.f.b)cout<<" "<<hex<<w;
  cout<<dec;
  for(int i:a.c)cout<<" "<<i;
  cout<<endl;
 }
}
