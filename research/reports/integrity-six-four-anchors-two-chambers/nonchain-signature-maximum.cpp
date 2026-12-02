#define SIG_NO_DRIVER
#include "signature-bound.cpp"
int main(int argc,char**argv){
 if(argc!=5)return 2;
 cap=stoull(argv[3]);doCsp=atoi(argv[4]);
 ifstream f(argv[1]),s(argv[2]);assert(f&&s);
 int d;f>>n;s>>d;assert(n==d&&n<=K*64);
 G.resize(n);W.resize(n);opt.resize(n);rIndex.assign(n*n,-1);B b={};
 for(int i=0;i<n;i++){
  int k;f>>k;assert(k==5||k==6);W[i]=k-4;
  int w,seen=0;for(int j=0;j<k;j++){f>>w;if(j<4)seen|=w&~15;else seen|=w&15;}
  int c;s>>c;assert(c>=0&&c<32);opt[i].resize(c);
  for(int &v:opt[i])s>>v;
  assert(is_sorted(opt[i].begin(),opt[i].end()));
  if(c&&seen)set1(b,i);
 }
 int edges=0;
 for(int i,j,h;s>>i>>j>>h;){
  assert(0<=i&&i<j&&j<n&&h>0&&rIndex[i*n+j]<0);
  auto &x=opt[i],&y=opt[j];Rel R;R.x.resize(x.size());R.y.resize(y.size());
  for(int a,c;h--;){
   assert(s>>a>>c);
   auto u=lower_bound(x.begin(),x.end(),a),v=lower_bound(y.begin(),y.end(),c);
   assert(u!=x.end()&&v!=y.end()&&*u==a&&*v==c);
   R.x[u-x.begin()]|=1u<<(v-y.begin());R.y[v-y.begin()]|=1u<<(u-x.begin());
  }
  set1(G[i],j);set1(G[j],i);++edges;
  rIndex[i*n+j]=rIndex[j*n+i]=rel.size();rel.push_back(move(R));
 }
 assert(s.eof());
 solve(b,0,{});
 cout<<"edges "<<edges<<" max "<<maxw+4<<" calls "<<calls<<" capped "<<(calls==cap)
     <<" rejected "<<fail<<" csp rejections "<<cspFailure<<" witness:";
 for(int u:best)cout<<" "<<u;
 cout<<endl;
}
