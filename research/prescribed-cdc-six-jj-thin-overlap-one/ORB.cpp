#include "helpers.cpp"
#include <unordered_set>
struct D{F a,b;auto operator<=>(D const&)const=default;};
bool sub(F a,F b){for(int k=0;k<4;k++)if(a.b[k]&~b.b[k])return false;return true;}
auto minima(vector<D> A){
 sort(A.begin(),A.end(),[](D const&a,D const&b){int sa=a.a.size()+a.b.size(),sb=b.a.size()+b.b.size();return pair{sa,a}<pair{sb,b};});
 vector<D> M;
 for(auto const&x:A){
  bool ok=true;
  for(auto const&y:M) if(sub(y.a,x.a)&&sub(y.b,x.b)){ok=false;break;}
  if(ok)M.push_back(x);
 }
 return M;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();
 D f;ifstream in(argv[1]);vector<D>A;
 while(in>>hex>>f.a.b[0]>>f.a.b[1]>>f.a.b[2]>>f.a.b[3]>>f.b.b[0]>>f.b.b[1]>>f.b.b[2]>>f.b.b[3]){
  int x,y;in>>dec>>x>>y;if(x!=f.a.size()||y!=f.b.size())abort();A.push_back(f);
 }
 auto M=minima(A);cerr<<"preorbits minima "<<M.size()<<"/"<<A.size()<<endl;
 set<D>C;
 for(auto const&m:M)for(int j=0;j<120;j++){
  F x{},y{};
  const int delta=(pm[j][16]<16?pm[j][16]:0);
  each(m.a,[&](int z){int r=pl[j][z]^delta;x.set(r);}); // adjust v last from A to total 0
  each(m.b,[&](int z){int r=pl[j][z]^delta^(delta<<4);y.set(r);}); // adjust v last and p last for total B
  C.insert({x,y});
 }
 A.assign(C.begin(),C.end());
 M=A;cerr<<"labelled representatives "<<M.size()<<"/"<<A.size()<<endl;
 for(auto const&t:M){for(U w:t.a.b)cout<<hex<<w<<" ";for(U w:t.b.b)cout<<hex<<w<<" ";cout<<dec<<t.a.size()<<" "<<t.b.size()<<endl;}
}
