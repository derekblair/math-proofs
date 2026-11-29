#define NOH355_LIBRARY
#include "noh355.cpp"
#include <numeric>
struct BItem{Sl s;C c;uint8_t privateCost,axis;};
vector<BItem> B;
vector<Marked> A;
int priority[256];
struct Node {
 Sl must;
 int a,b,l=-1,r=-1,bit=-1;
 uint8_t cut=0;
};
vector<Node> d;
bool contains(Sl const&m,Sl const&x){
 return !(x.a[0]&~m.a[0])&&!(x.a[1]&~m.a[1])&&!(x.a[2]&~m.a[2])&&!(x.a[3]&~m.a[3]);
}
int build(int l,int r){
 Node q{{{~U(0),~U(0),~U(0),~U(0)}},l,r};
 Sl any{};
 for(int i=l;i<r;i++){
  q.cut=max(q.cut,B[i].privateCost);
  for(int j=0;j<4;j++){q.must.a[j]&=B[i].s.a[j];any.a[j]|=B[i].s.a[j];}
 }
 int id=d.size();d.push_back(q);
 if(r-l<=16)return id;
 int split=-1;
 for(int j:priority)if((any.a[j>>6]^q.must.a[j>>6])>>(j&63)&1){split=j;break;}
 if(split<0)return id;
 int mid=partition(B.begin()+l,B.begin()+r,[&](auto const& x){return !(x.s.a[split>>6]>>(split&63)&1);})-B.begin();
 if(l==mid||r==mid)abort();
 d[id].bit=split;d[id].l=build(l,mid);d[id].r=build(mid,r);
 return id;
}
uint64_t visited=0,look=0,match=0,candidates=0,possible=0,qdone=0;
ofstream statesout;
void query(int k,Sl const& m,Marked const& a,int mode,int need){
 auto const &q=d[k];visited++;
 if(q.cut<need||!contains(m,q.must))return;
 if(q.bit<0){
  for(int j=q.a;j<q.b;j++){
   auto const &b=B[j];look++;
   if(b.privateCost<need||!contains(m,b.s))continue;
   match++;
   auto goods=actual(a.a,b.s);
   for(auto const &c:small3[mode]){
    if((goods&c.bits)||a.maxcut+c.c[1]<4||b.privateCost+c.c[2]<4)continue;
    candidates++;
    if(!fastCut(a.c,b.c,c))continue;
    possible++;
   }
  }
 }else{
  query(q.l,m,a,mode,need);
  if(m.a[q.bit>>6]>>(q.bit&63)&1)query(q.r,m,a,mode,need);
 }
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;init();initC();
 ifstream cp3(argv[2]);unsigned f,h,m;string s;
 while(cp3>>hex>>f>>h>>m>>s){
  auto &p=small3[h].emplace_back();p.bits=f;
  for(int i=0;i<8;i++)p.c[i]=s[i]-'0';
  minima[h]=m;
 }
 vector<int> fix;int push[5][5]{};
 for(int p=0;p<120;p++){
  int i=0,t=0;for(;pm[p][1<<i]!=16;i++){}
  for(;pm[p][1<<t]!=8;t++){}
  push[i][t]=p;
  if(i==4&&t==3)fix.push_back(p);
 }
 ifstream in(argv[1]);F u;C c;array<size_t,256> hist{};
 while(in>>hex>>u.b[0]>>u.b[1]>>u.b[2]>>u.b[3]){
  for(int i=0;i<16;i++){int r;in>>r;c.a[i]=r;}
  if(support(u)!=31||hats(u))continue;
  unordered_set<F,Hash> done;
  for(int i=0;i<5;i++)for(int t=0;t<5;t++)if(i!=t){
   int p=push[i][t],m=ub(get(c,1<<i));
   auto f=tr(u,pl[p]);if(done.contains(f))continue;
   auto cc=cp(c,p);
   if(!cabs(u))A.push_back({f,cc,makeSl(f,0),{},{},{},m});
   for(int j:fix){
    auto z=tr(f,pl[j]);if(!done.insert(z).second)continue;
    auto b=makeSl(z,1);
    for(int y=0;y<4;y++)for(U s=b.a[y];s;s&=s-1)hist[64*y+countr_zero(s)]++;
    unsigned vv=cabs(z);
    B.push_back({b,cp(cc,j),uint8_t(m),uint8_t(vv?countr_zero(vv):16)});
   }
  }
 }
 cerr<<"index A "<<A.size()<<" B "<<B.size()<<endl;
 iota(priority,priority+256,0);
 sort(priority,priority+256,[&](int i,int j){
  return min(hist[i],B.size()-hist[i])>min(hist[j],B.size()-hist[j]);
 });
 sort(B.begin(),B.end(),[](auto const&a,auto const&b){return a.axis<b.axis;});
 int roots[17];fill(roots,roots+17,-1);
 Sl needLine[16];
 for(int p=0;p<16;p++){
  F f;for(int v=0;v<16;v++)f.set(16*p+v);
  needLine[p]=makeSl(f,1);
 }
 for(int i=0;i<B.size();){
  int j=i+1,a=B[i].axis;
  while(j<B.size()&&B[j].axis==a)j++;
  roots[a]=build(i,j);i=j;
 }
 cerr<<"index nodes "<<d.size()<<endl;
 int maxA=argc==4?min((int)A.size(),atoi(argv[3])):A.size();
 for(int i=0;i<maxA;i++){
  auto const&a=A[i];
  for(int mode=0;mode<6;mode++){
   int need=5;
   for(auto const&s:small3[mode])if(a.maxcut+s.c[1]>=4)need=min(need,4-s.c[2]);
   if(need==5)continue;
   Sl permit{{~U(0),~U(0),~U(0),~U(0)}};
   for(unsigned h=minima[mode];h;h&=h-1){
    int u=countr_zero(h),x=u&3,y=u>>2;permit.a[y]&=~a.a.a[x];
   }
   for(int p=0;p<17;p++)if(roots[p]>=0&&(p==16||contains(permit,needLine[p])))
    query(roots[p],permit,a,mode,need);
   qdone++;
  }
  if(i%1000==0)cerr<<"A "<<i<<" queries "<<qdone<<" states "<<visited<<" pointsets "<<look<<" minstencil fits "<<match<<" exact checks "<<candidates<<" possible "<<possible<<endl;
 }
 cerr<<"DONE A "<<maxA<<" queries "<<qdone<<" states "<<visited<<" pointsets "<<look<<" minstencil fits "<<match<<" exact checks "<<candidates<<" possible "<<possible<<endl;
}
