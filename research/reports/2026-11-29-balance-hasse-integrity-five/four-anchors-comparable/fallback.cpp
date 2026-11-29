#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using U=__uint128_t; using I=__int128_t;
struct Order {int pos[4],l[24],u[24];uint32_t bit[24];int64_t diff[24];unsigned mixed;array<vector<uint32_t>,2> code;};
int rad[]{9,9,9,9,2,3,5,7}, stride[8];
vector<U> V(1377810); unordered_map<uint32_t,U> extra;
I fac[29], comb[16][16];
U val(uint32_t x){
 int at=0;bool found=true;
 for(int i=0;i<8;i++){int e=(x>>(4*i))&15;if(e>=rad[i])found=false;at+=e*stride[i];}
 if(found)return V[at];
 if(auto it=extra.find(x);it!=extra.end())return it->second;
 I v[29]={1},w[29]={};int lim=0;
 for(int j=0;j<4;j++){
  int a=x>>(4*j)&15,b=x>>(4*(j+4))&15;
  fill(begin(w),end(w),0);assert(lim+a+b+1<=28);
  for(int i=0;i<=lim;i++)if(v[i])for(int e=0;e<=b;e++)w[i+a+e+1]+=v[i]*(fac[i+a+e]/fac[i])*comb[b][e];
  lim+=a+b+1;copy(begin(w),end(w),begin(v));
 }
 I ni=0;for(int i=0;i<=lim;i++)ni+=v[i]*(fac[28]/fac[i]);assert(ni>0);
 U answer=0; for (int j=0;j<110;j++){ni*=2;answer<<=1;if(ni>=fac[28])ni-=fac[28],answer|=1;}extra[x]=answer;return answer;
}
struct B{I x=0,e=0;};B operator+(B a,B b){return {a.x+b.x,a.e+b.e};} B operator-(B a,B b){return {a.x-b.x,a.e+b.e};} B operator*(int a,B b){return {a*b.x,abs(a)*b.e};}
pair<uint32_t,int64_t> factor(int l,int u){
 if(l<0&&u==4)return {0,0};
 if(l<0)return {1u<<(4*u),0};
 if(u==4)return {1u<<(4*(l+4)),0};
 return {1u<<(4*u),(1ll<<(4*l))-(1ll<<(4*u))};
}
struct Eval {
 const Order& a; int half;
 B go(unsigned x,int l=-1,int u=4,int q=0){
  if(l>=u)return {};
  auto [base,delta]=factor(l,u);
  uint32_t z=a.code[0][x&((1u<<half)-1)]+a.code[1][x>>half]+q*base;
  int64_t shifts[12];int m=0;
  for(unsigned y=x&a.mixed;y;y&=y-1)shifts[m++]=a.diff[countr_zero(y)];
  if(delta)for(int j=0;j<q;j++)shifts[m++]=delta;
  return {sum(z,shifts,m,1),(I)1<<m};
 }
 I sum(uint32_t z,int64_t*sh,int m,int sign){
  if(!m)return sign*(I)val(z);
  auto d=sh[m-1];return sum(z,sh,m-1,sign)+sum(uint32_t((int64_t)z+d),sh,m-1,-sign);
 }
};
bool cert(B twice,B t){return 3*(twice.x-twice.e)>=2*(t.x+t.e)&&3*(twice.x+twice.e)<=4*(t.x-t.e);}
int main(int argc,char**argv){
 int forms,ns,no,ne;cin>>forms;
 FILE*f=fopen("anchor-volume-fp.bin","rb"); assert(f&&fread(V.data(),16,V.size(),f)==V.size());
 stride[0]=1;for(int i=1;i<8;i++)stride[i]=stride[i-1]*rad[i-1];
 fac[0]=1;for(int i=1;i<29;i++)fac[i]=i*fac[i-1];
 for(int b=0;b<16;b++)for(int e=0;e<=b;e++)comb[b][e]=(e%2?-1:1)*(fac[b]/fac[e]/fac[b-e]);
 for(int j=0;j<forms;j++){
  cin>>ns>>no>>ne;vector<Order> Os(no);int half=ns/2;
  for(auto&a:Os){
   for(int i=0,v;i<4;i++)cin>>v,a.pos[v]=i;
   a.mixed=0;
   for(int i=0;i<ns;i++){cin>>a.l[i]>>a.u[i];tie(a.bit[i],a.diff[i])=factor(a.l[i],a.u[i]);if(a.diff[i])a.mixed|=1u<<i;}
   for(int k=0;k<2;k++){a.code[k].resize(1u<<(k?ns-half:half));for(unsigned i=1;i<a.code[k].size();i++)a.code[k][i]=a.code[k][i&(i-1)]+a.bit[(k?half:0)+countr_zero(i)];}
  }
  if(argc>1&&atoi(argv[1])!=j)continue;
  ifstream in("res"+to_string(j)+".txt");ofstream out("bad"+to_string(j)+".txt");
  int done=0,fail=0,anch=0,outside=0;unsigned x;
  while(in>>x){B t{};for(auto&a:Os)t=t+Eval{a,half}.go(x);
   bool ok=false;
   for(unsigned y=x;y&&!ok;y&=y-1){int b=countr_zero(y);for(int a=0;a<4&&!ok;a++){
    B twice{};for(auto&o:Os)twice=twice+2*Eval{o,half}.go(x^(1u<<b),max(o.l[b],o.pos[a]),o.u[b],1);
    if(cert(twice,t))ok=true,anch++;
   }}
   for(unsigned y=x;y&&!ok;y&=y-1){int a=countr_zero(y);for(unsigned z=y&(y-1);z&&!ok;z&=z-1){int b=countr_zero(z);B twice{};
    for(auto&o:Os){Eval E{o,half};auto X=x^(1u<<a)^(1u<<b);
     twice=twice+E.go(X,o.l[a],o.u[b],2)-E.go(X,o.l[a],o.l[b],2)-E.go(X,o.u[a],o.u[b],2)+E.go(X,o.u[a],o.l[b],2);
    }
    if(cert(twice,t))ok=true,outside++;
   }}
   if(!ok){out<<x<<"\n";fail++;}
   ++done;
  }
  cout<<j<<" done="<<done<<" anc="<<anch<<" outside="<<outside<<" fail="<<fail<<" cache="<<extra.size()<<endl;
 }
}
