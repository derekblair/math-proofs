#define SIG_NO_DRIVER
#include "signature-bound.cpp"
#include "signature-ext.inc"
uint64_t cnt[34]={},c2=0;
void walk(B b,int N,const vector<uint32_t>&dom) {
 if(calls>=cap)return;
 calls++;cnt[N]++;
 for(int j=0;j<K;j++)while(b[j]){
  int u=64*j+__builtin_ctzll(b[j]);clr(b,u);
  if(N+W[u]>33)continue;
  B c; for(int z=0;z<K;z++)c[z]=b[z]&G[u][z];
  path.push_back(u);
  auto D=dom;D.push_back((1u<<opt[u].size())-1);
  if(extend_only_new(D)&&(!doCsp||exactCsp(D)))walk(c,N+W[u],D);else c2++;
  path.pop_back();if(calls>=cap)return;
 }
}
int main(int argc,char**argv){
 int k=atoi(argv[1]);cap=atoll(argv[2]);doCsp=argc>3&&atoi(argv[3]);
 B b;
 ifstream f("signature"+to_string(k));assert(f);
 int m;f>>n>>m;assert(n<=K*64);G.resize(n);W.resize(n);opt.resize(n);rIndex.assign(n*n,-1);b={};
 for(int i=0;i<n;i++){
  int d;f>>W[i]>>d;assert(d<32);opt[i].resize(d);for(int&x:opt[i])f>>x;
  if(d)set1(b,i);
 }
 int rows=0;for(int i,j,h;f>>i>>j>>h;){rows++;
  if(!h)continue;
  set1(G[i],j);set1(G[j],i);
  auto &x=opt[i],&y=opt[j];
  Rel R;R.x.resize(x.size());R.y.resize(y.size());
  for(int a,b;h--;){
   f>>a>>b;a=lower_bound(x.begin(),x.end(),a)-x.begin();b=lower_bound(y.begin(),y.end(),b)-y.begin();
   assert(a<(int)x.size()&&b<(int)y.size());R.x[a]|=1u<<b;R.y[b]|=1u<<a;
  }
  rIndex[i*n+j]=rIndex[j*n+i]=rel.size();rel.push_back(move(R));
 }
 assert(rows==m);

 walk(b,3,{});
 cout<<"calls "<<calls<<" capped "<<(calls==cap)<<" rejects "<<c2<<endl;
 for(int i=3;i<=33;i++)cout<<" "<<i<<":"<<cnt[i];cout<<endl;
}
