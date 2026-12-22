#include <random>
#include <numeric>
#define HTARGET_LIBRARY
#include "HTARGET555.cpp"
bool sub(F a,F b){for(int j=0;j<4;j++)if(a.b[j]&~b.b[j])return false;return true;}
struct Data{F f;C c;array<U16,16>A,B;int n;uint8_t pa,pb,pc;}; vector<Data> T;
struct Trie{F must;int lo,hi,left=-1,right=-1,bit=-1,mx;};vector<Trie> trie;vector<int> order;
int st[5][4];
array<vector<U16>,65536> convtab;
void prepare(){
 array<bool,65536>a{},b{};for(auto const&t:T){for(auto x:t.A)a[x]=true;for(auto x:t.B)b[x]=true;}
 vector<U16> bv;int bidx[65536];for(int i=0;i<65536;i++)if(b[i]){bidx[i]=bv.size();bv.push_back(i);}
 size_t la=0;for(int i=0;i<65536;i++)if(a[i]){
  ++la;auto &u=convtab[i];u.reserve(bv.size());
  for(auto j:bv)u.push_back(sum4(i,j));
 }
 for(auto&t:T)for(U16 &x:t.B)x=bidx[x];
 cerr<<"convolution exact table "<<la<<" x "<<bv.size()<<endl;
}
bool scalarok(F f){unsigned s[5]{};each(f,[&](int z){
 unsigned p=z>>4,v=z&15;
 p|=(popcount(p)&1)<<4;v|=(1^(popcount(v)&1))<<4;
 for(int j=0;j<5;j++)s[j]|=1<<(2*(p>>j&1)+(v>>j&1));
});for(int j=0;j<5;j++)if((s[j]&12)!=12)return false;return true;}
int build(int lo,int hi){
 F must=T[order[lo]].f,may;int mx=0;
 for(int i=lo;i<hi;i++){auto const&x=T[order[i]];for(int j=0;j<4;j++){must.b[j]&=x.f.b[j];may.b[j]|=x.f.b[j];}mx=max(mx,x.n);}
 int k=trie.size();trie.push_back({must,lo,hi,-1,-1,-1,mx});if(hi-lo<28)return k;
 vector<int> disagree;for(int j=0;j<4;j++)may.b[j]&=~must.b[j];each(may,[&](int z){disagree.push_back(z);});
 int b=-1,best=hi-lo;
 for(int z:disagree){
  int s=0;for(int i=lo;i<hi;i++)s+=T[order[i]].f.has(z);int score=abs(hi-lo-2*s);
  if(score<best){best=score;b=z;if(!best)break;}
 }
 if(b<0)return k;
 int mid=partition(order.begin()+lo,order.begin()+hi,[&](int i){return !T[i].f.has(b);})-order.begin();
 if(mid!=lo&&mid!=hi){int a=build(lo,mid),c=build(mid,hi);trie[k].left=a;trie[k].right=c;trie[k].bit=b;}
 return k;
}
uint64_t nodes=0,items=0;
int query(int q,F m,int n,C a,C b){
 ++nodes;auto const&x=trie[q];if(x.mx<n||!sub(x.must,m))return -1;
 if(x.left<0){for(int i=x.lo;i<x.hi;i++){auto const&t=T[order[i]];++items;if(t.n>=n&&sub(t.f,m)&&testCuts(a,b,t.c))return order[i];}return -1;}
 int p=query(x.left,m,n,a,b);if(p>=0||!m.has(x.bit))return p;
 return query(x.right,m,n,a,b);
}

array<U16,65536> tw;
vector<int> schedule;
int sw(int x){return x==1?2:x==2?1:x;}
int twincode(int x){return sw(x&3)+4*sw(x>>2);}
void taum(){
 for(int si=1;si<65536;si++)tw[si]=tw[si&(si-1)]|uint16_t(1u<<twincode(countr_zero(unsigned(si))));
 bool seen[16]{};
 for(int e:{5,9,1,13,4,7,0,3,12,15,8,10,2,6,11,14}){
  if(seen[e])continue;schedule.push_back(e);seen[e]=seen[twincode(e)]=true;
 }
 if(schedule.size()!=10)abort();
}
F miss(Data const&A,Data const&B,int n){
 F f;uint16_t mode[16]{};int count=256;
 auto block=[&](int e){
  int x=e&3,y=e>>2;unsigned m=0;
  for(int c=0;c<4&&m!=65535;c++)m|=convtab[A.A[4*c+y]][B.B[4*c+x]];
  return U16(65535^m);
 };
 for(int j=0;j<schedule.size();j++){
  int e=schedule[j],k=twincode(e);U16 x=block(e),y;
  if(e==k){x&=tw[x];mode[e]=x;count-=16-popcount(x);}
  else{
   if(x)x&=tw[block(k)];
   mode[e]=x;mode[k]=tw[x];count-=32-2*popcount(x);
  }
  if(count<n)return {};
  if(j==3 && !(mode[1]|mode[5]|mode[9]|mode[13]))return {};
  if(j==5 && !(mode[4]|mode[5]|mode[6]|mode[7]))return {};
 }
 for(int j=0;j<16;j++)for(U16 v=mode[j];v;v&=v-1)f.set(cpCode[j+16*countr_zero(v)]);
 return f;
}
int main(int argc,char**argv){
 init();initC();inits();demands();initMore();
 ifstream in(argv[1]);F f;C c;
 vector<int> fix;
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][16]==16)fix.push_back(p);
 vector<vector<int>> orb;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int d;in>>d;c.a[j]=d;}if(support(f)!=31||rich(f))continue;
  unordered_map<F,int,Hash> P;
  for(int p=0;p<120;p++){
   auto x=tr(f,pl[p]);if(P.contains(x))continue;
   int n=T.size();P[x]=n;auto d=cp(c,p);auto e=realize(x,d);
   T.push_back({x,d,e.A,e.B,x.size(),uint8_t(get(d,1)),uint8_t(get(d,16)),uint8_t(get(d,17))});
  }
  unordered_set<int> seen;
  for(auto [x,id]:P){
   if(seen.contains(id))continue;
   vector<int> o;
   for(int p:fix){int j=P.at(tr(x,pl[p]));if(seen.insert(j).second)o.push_back(j);}
   orb.push_back(move(o));
  }
 }
 sort(orb.begin(),orb.end(),[](auto const&a,auto const&b){return T[a[0]].n<T[b[0]].n;});
 if(argc>=4&&string(argv[3])=="order"){
  for(auto const& os:orb){
   for(int k:os){
    auto const& x=T[k];
    for(U q:x.f.b)cout<<hex<<q<<" ";
    for(unsigned q:x.c.a)cout<<hex<<q<<" ";
    cout<<"| ";
   }
   cout<<'\n';
  }
  return 0;
 }
 order.resize(T.size());iota(order.begin(),order.end(),0);build(0,order.size());
 prepare();taum();
 cerr<<"setup "<<T.size()<<" "<<orb.size()<<" nodes "<<trie.size()<<endl;

 if(argc>=4&&string(argv[3])=="test"){
  size_t s=0,shaped=0;
  std::mt19937 rng(75231);
  for(int z=0;z<200000;z++){
   const auto &AA=T[rng()%T.size()],&BB=T[rng()%T.size()];
   auto A=realize(AA.f,AA.c),B=realize(BB.f,BB.c);
   int n=rng()%150;F ref=noMatch(A,B),got=miss(AA,BB,n);
   int need=(ref.size()>=n&&scalarok(ref));if(need)++shaped;
   if((need&&!(ref==got))||(!sub(got,ref)))abort();
   ++s;
  }
  cerr<<"CONTROL "<<s<<" exact viable "<<shaped<<endl;
  return 0;
 }
 size_t raw=0,gate=0,allowed=0,pass=0,hit=0;ofstream out(argv[2]);
 int low=argc>=4?atoi(argv[3]):0, high=argc>=5?atoi(argv[4]):int(orb.size());
 cerr<<"outer shard "<<low<<" "<<high<<endl;
 for(int i=low;i<high;i++){
  auto const&A=T[orb[i][0]];
  for(int j=0;j<=i;j++)for(int k:orb[j]){
   auto const&B=T[k];++raw;
   if(!okShared[A.pb][B.pb])continue;++gate;
   int n=A.n;F m=miss(A,B,n);
   if(m.size()<n)continue;++allowed;
   if(!scalarok(m))continue;++pass;
   int h=query(0,m,n,A.c,B.c);
   if(h>=0){++hit;out<<hex;for(F f:{A.f,B.f,T[h].f})for(U x:f.b)out<<x<<" ";out<<dec<<endl;}
  }
  if(i%500==0)cerr<<"i "<<i<<" size "<<A.n<<" raw "<<raw<<" gate "<<gate<<" allowed "<<allowed<<" pass "<<pass<<" nodes "<<nodes<<" items "<<items<<" hit "<<hit<<endl;
 }
 cerr<<"DONE raw "<<raw<<" gate "<<gate<<" allowed "<<allowed<<" pass "<<pass<<" nodes "<<nodes<<" items "<<items<<" hit "<<hit<<endl;
}
