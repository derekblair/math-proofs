#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"

bool overlap5(F a,F b){for(int k=0;k<4;k++)if(a.b[k]&b.b[k])return true;return false;}
struct Raw{F f;C c;};
using Cap = array<uint8_t,32>;

bool subset(F a,F b){for(int k=0;k<4;k++)if(a.b[k]&~b.b[k])return false;return true;}
int main(int argc,char**argv){
 if(argc!=6)return 2;init();initC();
 ifstream in(argv[1]);int k;U f;map<U,Part>small;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}
  if(k==3)small.emplace(f,p);
 }
 if(small.size()!=58)return 3;
 ifstream min(argv[2]);vector<F>low;F ff;unordered_map<F,int,Hash> ids;
 while(min>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){ids.emplace(ff,low.size());low.push_back(ff);}
 if(low.size()!=17595)return 4;
 vector<int>order;for(int i=0;i<low.size();i++)order.push_back(i);
 sort(order.begin(),order.end(),[&](int i,int j){return pair{-low[i].size(),i}<pair{-low[j].size(),j};});
 ifstream src(argv[3]);vector<tuple<U,int,int>> probes;
 vector<bool>wanted(low.size());
 int i,j;
 while(src>>hex>>f>>dec>>i>>j){
  if(!small.contains(f)||i<0||j<0||i>=low.size()||j>=low.size())return 5;
  probes.emplace_back(f,i,j);wanted[i]=wanted[j]=true;
 }
 if(probes.size()!=5076)return 6;
 vector<unordered_map<F,C,Hash>> owners(low.size());
 ifstream db(argv[4]);C c;
 uint64_t raw=0,links=0;
 while(db>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(int m=0;m<16;m++){int n;if(!(db>>n)||n<1||n>=18)return 7;c.a[m]=n;}
  if(support(ff)!=31||rich(ff))continue;++raw;
  auto it=find_if(order.begin(),order.end(),[&](int i){return subset(low[i],ff);});
  if(it==order.end())return 8;
  for(int p=0;p<120;p++){
   int i=ids.at(tr(low[*it],pl[p]));
   if(!wanted[i])continue;++links;
   auto z=tr(ff,pl[p]);raise(owners[i][z],cp(c,p));
  }
 }
 int phi[256],back[1024],trans[16][256];
 fill(begin(back),end(back),-1);static int pal[4]{0,3,1,2};
 for(int j=0;j<256;j++){
  int z=0;for(int m=0;m<4;m++){int b=(j>>m&1)+2*(j>>(4+m)&1);z|=pal[b]<<(2*(m+1));}
  phi[j]=z;back[z|2]=j;
 }
 for(int r=0;r<16;r++)for(int j=0;j<256;j++){
  int v=phi[j]^packed(7,r,true),x=v&3;
  trans[r][j]=x==2?back[v]:x==3?back[flip6(v)]:-1;
 }
 int absent=idC(pt(0,1)),present=idC(pt(1,0));
 uint64_t exact=0,disj=0,live=0;
 ofstream out(argv[5]);
 for(auto [f,i,j]:probes){
  auto const&p=small.at(f);
  for(auto const&[g,cg]:owners[j]){
   F gm{};each(g,[&](int z){for(U s=f;s;s&=s-1){int a=trans[countr_zero(s)][z];if(a>=0)gm.set(a);}});
   Cap G{};for(int x=1;x<32;x++)G[x]=product[cg.a[x>>1]][p.c[x&7]];
   for(auto const&[e,ce]:owners[i]){
    ++exact;
    if(overlap5(e,gm))continue;++disj;
    bool yes=true;
    for(int x=1;x<32;x++)if(!ok[product[ce.a[x>>1]][x&1?present:absent]][G[x]]){yes=false;break;}
    if(!yes)continue;
    if(++live<=50){
     out<<hex<<f;for(auto word:e.b)out<<" "<<word;for(auto word:g.b)out<<" "<<word;out<<endl;
    }
   }
  }
 }
 cout<<"exact thin owner expansion raw "<<raw<<" links "<<links<<" coarse "<<probes.size()<<" tested "<<exact<<" disjoint "<<disj<<" residual "<<live<<endl;
}
