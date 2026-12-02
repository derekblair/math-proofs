#define SIG_NO_DRIVER
#include "nonchain-chambers.inc"
#include <memory>
#include "signature-bound.cpp"
uint64_t by[70]={}, all=0,pair2=0,balanced=0,opposite=0,fallback=0;
int preferred=0;
std::unique_ptr<VC4::Tables> tab;
uint64_t completeStart=0;
bool emit=false;
std::vector<std::vector<int>> T;
std::vector<int> root;
std::string decimal(VC4::I x){
 if(!x)return "0";
 std::string t;for(;x;x/=10)t.push_back('0'+x%10);
 reverse(t.begin(),t.end());return t;
}
uint64_t probeEvery=0,audits=0;
int low=0,rootLo=0,rootHi=1000;
bool requireComplete=false;
bool check(int n){
 auto c=tab->split(path,n);auto z=c[0]+c[1];
 assert(z>0);
 const auto x=c[preferred];
 bool audit=probeEvery&&calls%probeEvery==0;
 bool use=!(z<=3*x&&3*x<=2*z)&&3*x>=z;
 if(z<=3*x&&3*x<=2*z)++balanced;
 else if(3*x<z)++opposite;
 else ++fallback;
 if(!audit&&!(emit&&use))return true;
 std::vector<uint64_t> p(root.begin(),root.end());int m=4,pairs=0;
 for(int j:path){
   auto lift=[&](uint64_t v){return (v&15)|((v&~15)<<(m-4));};
   for(int i=0;i<4;i++)p[i]|=lift(T[j][i]);
   for(int i=4;i<(int)T[j].size();i++)p.push_back(lift(T[j][i]));
   m+=T[j].size()-4;pairs+=T[j].size()==6;
 }
 assert(m==n);
 for(int k=0;k<n;k++)for(int j=0;j<n;j++)if((p[j]>>k)&1)p[j]|=p[k];
 if(audit){
   ++audits;int a=0,b=0;
   for(int i=0;i<4;i++)if(tab->chamber[0][i]!=tab->chamber[1][i]){
    a=tab->chamber[0][i];b=tab->chamber[1][i];break;
   }
   assert(a!=b);
   cerr<<"sample "<<n<<" "<<pairs<<" "<<a<<" "<<b<<" "<<decimal(c[0])<<" "<<decimal(c[1]);
   for(auto y:p)cerr<<" "<<y;
   cerr<<"\n";
 }
 if(emit&&use){cout<<calls%1000000000<<" 0 0";for(auto y:p)cout<<" "<<y;cout<<"\n";}
 return true;
}
uint32_t projection(const vector<uint32_t>& R,uint32_t mask){
 uint32_t w=0;for(;mask;mask&=mask-1)w|=R[__builtin_ctz(mask)];return w;
}
void exact_count(B b,int value,const vector<uint32_t>&dom,int pairs){
 if(calls==cap)return;
 calls++;++by[value+4];
 if(pairs>=2)all++;
 if(value+4>=low&&pairs>=2){pair2++;if(uint64_t(calls)>completeStart)check(value+4);}
 for(int i;(i=pop(b))>=0;){
  clr(b,i);
  if(path.empty()&&(i<rootLo||i>=rootHi))continue;
  uint32_t q=(1u<<opt[i].size())-1;
  for(int j=0;j<(int)path.size()&&q;j++){
   int u=path[j];auto &r=rel[rIndex[i*n+u]];
   q&=projection(r.x,dom[j]); // ascending catalogue order u<i
  }
  if(!q){++fail;continue;}
  B c;for(int j=0;j<K;j++)c[j]=b[j]&G[i][j];
  path.push_back(i);auto D=dom;D.push_back(q);
  tab->invalidate(path.size());
  if(!propagate(D))fail++;
  else exact_count(c,value+W[i],D,pairs+(W[i]==2));
  path.pop_back();
  if(calls==cap)return;
 }
}
int main(int argc,char**argv){
 if(argc<6||argc>12)return 2;
 cap=stoull(argv[3]);low=atoi(argv[4]); if(argc>6)completeStart=stoull(argv[6]);if(argc>7)emit=atoi(argv[7]);if(argc>8)probeEvery=stoull(argv[8]);
 if(argc>9)rootLo=stoi(argv[9]);if(argc>10)rootHi=stoi(argv[10]);
 if(argc>11)requireComplete=atoi(argv[11]);
 assert(0<=rootLo&&rootLo<=rootHi);
 ifstream f(argv[1]),s(argv[2]);assert(f&&s);
 int d;f>>n;s>>d;assert(n==d&&n<=K*64);
 G.resize(n);W.resize(n);opt.resize(n);rIndex.assign(n*n,-1);B b={};
 for(int i=0;i<n;i++){
  int k;f>>k;assert(k==5||k==6);W[i]=k-4;
  int w,seen=0;vector<int> z; for(int j=0;j<k;j++){f>>w;z.push_back(w);if(j<4)seen|=w&~15;else seen|=w&15;} T.push_back(z);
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
 root=vector<int>(4);for(int j=0;j<4;j++)root[j]=T[0][j]&15;
 tab=std::make_unique<VC4::Tables>(root,T);
 auto run=std::string(argv[5]);assert(run.size()==4);
 VC4::C wanted;for(int i=0;i<4;i++)wanted[i]=run[i]-'0';
 assert(wanted==tab->chamber[0]||wanted==tab->chamber[1]);
 preferred=(wanted==tab->chamber[1]);
 exact_count(b,0,{},0);
 cerr<<"edges "<<edges<<" calls "<<calls<<" capped "<<(calls==cap)<<" rejected "<<fail
     <<" at least two residual pairs "<<all<<" and n>="<<low<<" "<<pair2<<" balanced "<<balanced<<" opposite "<<opposite<<" fallback "<<fallback<<" samples "<<audits<<endl;
 for(int n=4;n<70;n++)if(by[n])cerr<<n<<":"<<by[n]<<" ";
 cerr<<endl;
 if(requireComplete&&calls==cap)return 5;
}
