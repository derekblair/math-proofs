#define SIG_NO_DRIVER
#include "signature-bound.cpp"
using U=uint64_t;
vector<U> out;
void check(B b,U chosen,vector<uint32_t>&scope){
 out.push_back(chosen);
 for(int j=0;j<K;j++)while(b[j]){
  int u=64*j+__builtin_ctzll(b[j]);clr(b,u);
  B c;for(int z=0;z<K;z++)c[z]=b[z]&G[u][z];
  path.push_back(u);auto d=scope;d.push_back((1u<<opt[u].size())-1);
  if(propagate(d)&&exactCsp(d))check(c,chosen|(1ull<<u),d);
  path.pop_back();
 }
}
int main(){
 int tests;cin>>tests;
 for(int loop=0;loop<tests;loop++){
  cin>>n;assert(n<=18);G.assign(n,B{});opt.resize(n);rIndex.assign(n*n,-1);rel.clear();out.clear();
  B b={};
  for(int i=0,d;i<n;i++){cin>>d;opt[i].resize(d);if(d)set1(b,i);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   int m;cin>>m;
   if(!m)continue;
   Rel R;R.x.resize(opt[i].size());R.y.resize(opt[j].size());
   for(int h=0,a,c;h<m;h++){
    cin>>a>>c;R.x[a]|=1u<<c;R.y[c]|=1u<<a;
   }
   rIndex[i*n+j]=rIndex[j*n+i]=rel.size();rel.push_back(move(R));
   set1(G[i],j);set1(G[j],i);
  }
  vector<uint32_t>d;
  check(b,0,d);
  sort(out.begin(),out.end());for(auto x:out)cout<<x<<" ";cout<<"\n";
 }
}
