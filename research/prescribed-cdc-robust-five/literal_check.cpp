#define main original_census_main
#include "paircheck.cpp"
#undef main
#include <random>
#include <stdexcept>
#include <set>
using namespace std;

struct Node { int a,b,mark; };
vector<Node> nodes; 
void need(bool h){if(!h)throw runtime_error("literal model mismatch");}
mt19937 rng(128199);
int make(int n) {
 if(n==1){int k=nodes.size();nodes.push_back({-1,-1,int(rng()%5)});return k;}
 int a=1+rng()%(n-1);
 int l=make(a),r=make(n-a),k=nodes.size();nodes.push_back({l,r,-1});return k;
}
struct Literal { vector<int> t[4]; };
Literal direct(int k) {
 auto [a,b,m]=nodes[k];
 Literal x;
 if(m>=0){for(int i=1;i<=3;i++) x.t[i]={i<<(2*m)};return x;}
 auto y=direct(a),z=direct(b);
 for(int p=1;p<=3;p++){
  set<int> out;
  for(int c=1;c<=3;c++)if(c!=p)
   for(int yf:y.t[c])for(int zf:z.t[c^p])out.insert(yf^zf);
  x.t[p]={out.begin(),out.end()};
 }
 return x;
}
F pack(Literal x) {
 F z;
 for(int t:x.t[1]){
  int p=0,v=0,acc=0;
  for(int m=0;m<5;m++){
   int c=(t>>(2*m))&3;acc^=c;
   if(m<4){if(c&1)v|=1<<m;if(c&2)p|=1<<m;}
  }
  need(acc==1);z.set(16*p+v);
 }
 return z;
}
F rec(int k){
 auto [a,b,m]=nodes[k];if(m<0)return combine(rec(a),rec(b));
 F z;z.set(m==4?0:1<<m);return z;
}
pair<int,int> bare(int k,int m) {
 auto [a,b,mark]=nodes[k]; 
 if(mark>=0)return m>>mark&1?pair(99,0):pair(0,99);
 auto [a0,a1]=bare(a,m);auto [b0,b1]=bare(b,m);
 return {min(a0,a1+1)+min(b0,b1+1),min(a0+1,a1)+min(b0+1,b1)};
}
int literalCut(int k,int m,int t){
 int idx=0;vector<int> v(k+1,-1);
 // Nodes are topologically identified only within this connected root tree.
 auto visit=[&](auto &self,int x)->void{
  auto [a,b,c]=nodes[x];if(c>=0)v[x]=m>>c&1;else{self(self,a);self(self,b);v[x]=2+idx++;}
 };
 visit(visit,k);
 int z=99;
 for(int msk=0;msk<(1<<idx);msk++){
  auto side=[&](int x){return v[x]<2?v[x]:((msk>>(v[x]-2))&1);};
  int n=(side(k)!=t);
  for(int x=0;x<=k;x++)if(v[x]>=2){auto [a,b,c]=nodes[x];n+=(side(x)!=side(a))+(side(x)!=side(b));}
  z=min(z,n);
 }
 return z;
}
C cc(int k){
 auto [a,b,m]=nodes[k];C f;
 if(m<0)return fork(cc(a),cc(b));
 for(int i=0;i<16;i++)f.a[i]=idC((i>>m&1)?pt(1,0):pt(0,1));
 return f;
}
bool purePair(const vector<int>& colors) {
 set<int> s(colors.begin(),colors.end());
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  bool good=true;
  for(int c=1;c<=3;c++){
   int d=(c<<(2*i))^(c<<(2*j));
   for(int t:colors)if(!s.contains(t^d)){good=false;break;}
   if(!good)break;
  }
  if(good)return true;
 }
 return false;
}
int directRich(F z) {
 bool vertical=false,horizontal=false;
 for(int i=0;i<16;i++){
  bool v=true,h=true;
  for(int j=0;j<16;j++){
   v&=z.has(16*i+j);h&=z.has(16*j+i);
  }
  vertical|=v; horizontal|=h;
 }
 return vertical?1:(horizontal?2:0);
}
int main() {
 init();initC();
 for(int k=0;k<700;k++){
  nodes.clear();
  int a=make(1+rng()%10),b=make(1+rng()%10);
  int r=nodes.size();nodes.push_back({a,b,-1});
  for(int x:{a,b,r}){
   auto lit=direct(x);auto f=pack(lit);
   need(f==rec(x));need(purePair(lit.t[1])==pairStab(f));need(directRich(f)==rich(f));
   int q=rng()%120;
   auto saved=nodes;
   for(auto &n:nodes)if(n.mark>=0)n.mark=countr_zero(unsigned(pm[q][1<<n.mark]));
   need(tr(f,pl[q])==pack(direct(x)));
   need(cp(cc(x),ip[q])==([&](){auto save=nodes;nodes=saved;auto res=cc(x);nodes=save;return res;})());
   nodes=saved;
  }
  // Exhaustively check realized sibling costs on small sides, and directly
  // calculate unrooted glued minimum from their chosen root-side values.
  auto ca=cc(a),cb=cc(b);
  bool good=true;
  for(int m=0;m<16;m++){
   auto [a0,a1]=bare(a,m);auto [b0,b1]=bare(b,m);
   int x=min({4,a0,a1+1}),y=min({4,a0+1,a1});
   int z=min({4,b0,b1+1}),w=min({4,b0+1,b1});
   need(ca.a[m]==idC(pt(x,y))&&cb.a[m]==idC(pt(z,w)));
   if(k<90){
    need(x==min(4,literalCut(a,m,0)));need(y==min(4,literalCut(a,m,1)));
    need(z==min(4,literalCut(b,m,0)));need(w==min(4,literalCut(b,m,1)));
   }
   int best=min({a0+b0,a0+b1+1,a1+b0+1,a1+b1});
   if(m>0)good&=best>=4;
  }
  need(robust(ca,cb)==good);
 }
 cout<<"700 literal palette forks and splits; explicit terminals, relabeling, all 15 complementary cuts, cut assignments, Kij and row/fiber controls PASS"<<endl;
}
