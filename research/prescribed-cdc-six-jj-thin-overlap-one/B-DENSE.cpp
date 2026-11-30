#include "helpers.cpp"
#include <unordered_set>
struct P{array<array<uint16_t,4>,4>s,t;F f;int cap;};
struct D{F a,b;bool operator==(D const&)const=default;};
struct Dhash{size_t operator()(D const&q)const{return Hash{}(q.a)^rotl(Hash{}(q.b),27);}};
int sigma[4]{0,3,2,1};
int sig16[16],map0part[4][4][16],map1part[4][4][16];
inline uint16_t conv16(unsigned a,unsigned b){
 if(!a||!b)return 0;
 if(popcount(a)+popcount(b)>16)return 65535;
 if(popcount(a)>popcount(b))swap(a,b);
 uint16_t s=0;for(;a;a&=a-1) s|=xs[countr_zero(a)][b];return s;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();
 vector<int> fix;for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2)fix.push_back(p);
 int norm[256];for(int z=0;z<256;z++) norm[z]=((z>>4)^(z&15))*16+(z&15);
 for(int w=0;w<16;w++)sig16[w]=((w>>2)^(w&3))*4+(w&3);
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int r=0;r<16;r++){
  int p=(r>>2)*4+(x>>1)*2+(y>>1),v=(r&3)*4+(x&1)*2+(y&1);
  map0part[x][y][r]=16*p+v;
  map1part[x][y][r]=norm[16*p+v];
 }
 int sz;ifstream in(argv[1]);vector<P>L;vector<int> lead;
 while(in>>sz){
  P q{};for(auto&w:q.f.b)in>>hex>>w;int i,j;in>>dec>>q.cap>>i>>j;
  bool canon=true;for(auto pi:fix)if(tr(q.f,pl[pi])<q.f){canon=false;break;}
  if(canon)lead.push_back(L.size());
  each(q.f,[&](int z){
   int p=z>>4,v=z&15;
   int a=2*(p&1)+(v&1),b=(p&2)+((v>>1)&1),w=(p&12)+(v>>2);
   q.s[a][b]|=1<<w;q.t[sigma[a]][sigma[b]]|=1<<sig16[w];
  });L.push_back(q);
 }
 cerr<<"left first "<<lead.size()<<" vs "<<L.size()<<endl;
 int ok[18][18]{};
 for(int i=1;i<18;i++)for(int j=1;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){ok[i][j]|=a+c>=4&&b+d>=4;});});
 unordered_set<D,Dhash> results;
 uint64_t checked=0,small=0;int mina=256,minb=256;int ca=atoi(argv[2]),cb=atoi(argv[3]);
 for(int i:lead)for(auto const&r:L){
  auto const&l=L[i];
  if(!ok[product[l.cap][2]][product[r.cap][2]])continue;
  ++checked;D d{};
  for(int y=0;y<4;y++)for(int x=0;x<4;x++){
   uint16_t u=0,v=0;
   for(int c=0;c<4;c++){u|=conv16(l.s[c][x],r.s[c][y]);v|=conv16(l.s[c][x],r.t[c][y]);}
   for(unsigned w=u;w;w&=w-1)d.a.set(map1part[x][y][countr_zero(w)]);
   for(unsigned w=v;w;w&=w-1)d.b.set(map1part[x][y][countr_zero(w)]);
  }
  int na=d.a.size(),nb=d.b.size();mina=min(mina,na);minb=min(minb,nb);
  if(na+ca<=256&&nb+cb<=256){++small;results.insert(d);}
  if(checked%5000000==0)cerr<<"checks "<<checked<<" min "<<mina<<","<<minb<<" unresolved "<<small<<","<<results.size()<<endl;
 }
 cerr<<"singleton feasible oriented lower joins "<<checked<<", nonfull paired codes "<<results.size()<<", small "<<small<<", min "<<mina<<","<<minb<<endl;
 for(auto const&t:results){for(U w:t.a.b)cout<<hex<<w<<" ";for(U w:t.b.b)cout<<hex<<w<<" ";cout<<dec<<t.a.size()<<" "<<t.b.size()<<endl;}
}
