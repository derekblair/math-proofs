#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
#include <algorithm>
using U=uint64_t;using H=std::array<unsigned,33>;
static constexpr U K[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
U move(U s,int r){
 for(int i=0;i<6;i++)if(r>>i&1){int k=1<<i;s=((s&K[i])<<k)|((s&~K[i])>>k);}
 return s;
}
std::array<int,64> der(U x){
 std::array<int,64> A{};
 for(int r=1;r<64;r++)A[r]=std::popcount(x&move(x,r));
 return A;
}
U bit(int x){return U(1)<<x;}
#include <map>
#include <set>
#include <sstream>

using W=std::array<int,64>;
struct Template{U sites,neg,mask;W d,w;};
W unsigned_w(U sites){
 W out{};
 for(int y=0;y<64;y++){
  int a=0;
  for(U x=sites;x;x&=x-1)a+=1-2*(std::popcount(unsigned(y&std::countr_zero(x)))&1);
  out[y]=std::abs(a);
 }
 return out;
}
std::set<W> profiles(const Template &p,U target,const W& budget,bool first=false,std::set<W>* maps=nullptr){
 auto d=der(target);H td{},pd{};
 for(int i=1;i<64;i++){td[d[i]]++;pd[p.d[i]]++;}
 if(td!=pd)return {};
 std::array<int,63> order{};for(int i=0;i<63;i++)order[i]=i+1;
 std::stable_sort(order.begin(),order.end(),[&](int a,int b){return td[d[a]]<td[d[b]];});
 W dom{},img{};
 int h=1;U span=1;
 for(int e:order){
  if(span&bit(e))continue;
  for(int x=0;x<h;x++){dom[x+h]=dom[x]^e;span|=bit(dom[x+h]);}
  h*=2;if(h==64)break;
 }
 assert(h==64);
 std::set<W> out;
 auto walk=[&](auto&& self,int h,U ispan)->void{
  if(first&&!out.empty())return;
  if(h==64){
   U tmp=0;W w{};
   for(int i=0;i<64;i++){
    if(target&bit(dom[i]))tmp|=bit(img[i]);
    w[dom[i]]=p.w[img[i]];
   }
   int o=std::countr_zero(tmp);bool phase=false;
   for(U x=p.mask;x;x&=x-1)if(move(tmp,o^std::countr_zero(x))==p.mask){phase=true;break;}
   if(phase){
    out.insert(w);
    if(maps){W m;for(int i=0;i<64;i++)m[dom[i]]=img[i];maps->insert(m);}
   }
   return;
  }
  for(int e=1;e<64;e++){
   if(ispan&bit(e))continue;
   bool ok=true;U ext=ispan;
   for(int i=0;i<h;i++){
    int v=img[i]^e,y=dom[i+h];
    if(p.d[v]!=d[y]||p.w[v]>budget[y]){ok=false;break;}
    img[i+h]=v;ext|=bit(v);
   }
   if(ok)self(self,2*h,ext);
  }
 };
 walk(walk,1,1);return out;
}
int main(int argc,char**argv){
 assert(argc==3);
 std::ifstream cats("rank6-expanded-ten-orbits.log");
 std::map<std::pair<int,int>,std::vector<Template>> P;
 std::string line;
 for(;std::getline(cats,line);){
  if(line.rfind("orbits ",0)==0)continue;
  std::istringstream i(line);int m,n;Template a{};
  assert(i>>m>>n>>std::hex>>a.sites>>a.neg>>a.mask);
  a.w=unsigned_w(a.sites);a.d=der(a.mask);P[{m,n}].push_back(a);
 }
 std::ifstream cx("rank5-eleven-low-orbits.log");
 for(;std::getline(cx,line);){
  if(line.rfind("11 10 ",0)!=0)continue;
  std::istringstream i(line);int m,n;Template a{};
  assert(i>>m>>n>>std::hex>>a.sites>>a.neg>>a.mask);
  a.mask|=a.mask<<32;a.w=unsigned_w(a.sites);a.d=der(a.mask);P[{11,20}].push_back(a);
 }
 int aw=31,bw=std::atoi(argv[1]),index=1;
 int shard=std::atoi(argv[2]);assert((bw==31||bw==34)&&shard>=0&&shard<64);
 const auto haszero=[](const Template&t){return std::find(t.w.begin()+1,t.w.end(),0)!=t.w.end();};
 for(int w:{31,34,37}){
  auto&v=P.at({10,w});v.erase(std::remove_if(v.begin(),v.end(),[&](const auto&t){return !haszero(t);}),v.end());
 }
 assert((P.at({10,31}).size()==1&&P.at({10,34}).size()==3&&P.at({10,37}).size()==6&&P.at({11,20}).size()==1));
 const auto&B=P.at({10,bw});const auto &AB=P.at({10,aw});
 assert(index>0&&size_t(index)<=AB.size());
 auto &first=AB[index-1];U A=first.mask;W a=first.w,cap{};
 for(int y=1;y<64;y++)cap[y]=11-a[y];
 const Template&c=P.at({11,20}).front();
 std::set<W> autos;
 auto same=profiles(c,c.mask,c.w,false,&autos);
 assert(same==std::set<W>{c.w}&&!autos.empty());
 std::vector<const W*> G;
 for(const auto &g:autos)G.push_back(&g);
 printf("Template %d original linear stabilizer %zu active %zu\n",index,autos.size(),G.size());fflush(stdout);
 W dom{},img{};U used=1;
 for(int n=1;n<64;n*=2){
  int pick=-1,score0=-1;
  for(int d=1;d<64;d++){
   if(used&bit(d))continue;
   int score=0;
   for(int i=0;i<n;i++)score+=a[dom[i]^d]*a[dom[i]^d];
   if(score>score0){score0=score;pick=d;}
  }
  assert(pick>0);
  for(int i=0;i<n;i++){dom[i+n]=dom[i]^pick;used|=bit(dom[i+n]);}
 }
 std::array<U,64> allowed{};
 for(int y=1;y<64;y++)for(int w=1;w<64;w++)if(c.w[w]<=cap[y])allowed[y]|=bit(w);
 std::array<uint64_t,7> depth{};
 uint64_t unsignedBoth=0,shiftcount=0,histok=0,bounded=0,slots=0,candidates=0;
 std::vector<H> bh(B.size());
 for(size_t j=0;j<B.size();j++)for(int x=1;x<64;x++)bh[j][B[j].d[x]]++;
 auto run=[&](auto&& self,int h,U imspan,const std::vector<const W*> &sub)->void{
  depth.at(std::countr_zero(unsigned(h)))++;
  if(h==64){
   W cb{},cs{};U base=0;
   for(int i=0;i<64;i++){
    int y=dom[i],w=img[i];if(c.mask&bit(w))base|=bit(y);
    cb[y]=cap[y]-c.w[w];cs[y]=c.w[w];
   }
   assert(std::popcount(base)==20);
   bool room=false;
   for(const auto&b:B){
    int okay=true;
    for(int k=2;k<=10;k+=2){
     int free=0,want=0;
     for(int y=1;y<64;y++){free+=cb[y]>=k;want+=b.w[y]>=k;}
     if(free<want){okay=false;break;}
    }
    room|=okay;
   }
   if(!room)return;
   unsignedBoth++;
   for(int r=0;r<64;r++){
    U z=move(base,r),orig=~(A^z);
    int n=std::popcount(orig);
    if(bw==31 && n!=29&&n!=31&&n!=33)continue;
    if(bw==34 && n!=33&&n!=35)continue;
    shiftcount++;
    auto d=der(orig);
    auto test=[&](int i,int j){
     int si=i<0?0:((orig>>i&1)?-1:1),sj=j<0?0:((orig>>j&1)?-1:1);
     H hist{};unsigned live=(1u<<bh.size())-1;candidates++;
     for(int x=1;x<64;x++){
      int z=d[x]+2*((i>=0?si*int(orig>>(i^x)&1):0)+(j>=0?sj*int(orig>>(j^x)&1):0)+
              ((i>=0&&j>=0&&(i^j)==x)?si*sj:0));
      if(z<0||z>32)return;
      unsigned count=++hist[z];
      for(size_t k=0;k<bh.size();k++)if(count>bh[k][z])live&=~(1u<<k);
      if(!live)return;
     }
     U b=orig^(i>=0?bit(i):0)^(j>=0?bit(j):0);
     assert(std::popcount(b)==bw);
     U zero=~(A|z|b),two=((A&z)|(A&b)|(z&b))&~(A&b&z);
     assert(!zero&&2*std::popcount(two)+std::popcount(A&z&b)<=12);
     auto dr=der(b);H scalar{};for(int r=1;r<64;r++)scalar[dr[r]]++;
     assert(scalar==hist);histok++;
     bool found=false;
     for(const auto&t:B)if(!profiles(t,b,cb,true).empty())found=true;
     if(found){
      bounded++;
      printf("LIVE %d A %016llx B %016llx C %016llx\n",bw,(unsigned long long)A,(unsigned long long)b,(unsigned long long)z);
     }
    };
    U add=A^z,remove=A&z;
    if(bw==34){
     for(U e=n==33?add:remove;e;e&=e-1)test(std::countr_zero(e),-1);
    }else if(n==31){
     test(-1,-1);
     for(U x=add;x;x&=x-1)for(U y=remove;y;y&=y-1)test(std::countr_zero(x),std::countr_zero(y));
    }else{
     U tab=n==29?add:remove;
     for(U x=tab;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)test(std::countr_zero(x),std::countr_zero(y));
    }
   }
   return;
  }
  U choices=allowed[dom[h]]&~imspan;
  while(choices){
   int v=std::countr_zero(choices);choices&=choices-1;
   if(shard!=0&&h==1&&v!=shard)continue;
   bool leader=true;
   for(auto g:sub)if((*g)[v]<v){leader=false;break;}
   if(!leader)continue;
   U add=imspan|bit(v);bool ok=true;img[h]=v;
   for(int i=1;i<h;i++){
    int u=img[i]^v,y=dom[i+h];
    if(!(allowed[y]&bit(u))){ok=false;break;}
    img[i+h]=u;add|=bit(u);
   }
   if(ok){
    if(sub.size()==1)self(self,2*h,add,sub);
    else{
     std::vector<const W*> stable;
     for(auto g:sub)if((*g)[v]==v)stable.push_back(g);
     assert(!stable.empty());self(self,2*h,add,stable);
    }
   }
  }
 };
 run(run,1,1,G);
 for(auto n:depth){printf(" %llu",(unsigned long long)n);slots+=n;}
 printf("\nRelaxed mixed\nC template %d matrices %llu slots %llu room %llu shifts %llu candidates %llu histogram %llu bounded %llu\n",
 index,(unsigned long long)depth[6],(unsigned long long)slots,(unsigned long long)unsignedBoth,
 (unsigned long long)shiftcount,(unsigned long long)candidates,(unsigned long long)histok,(unsigned long long)bounded);
 return bounded!=0;
}
