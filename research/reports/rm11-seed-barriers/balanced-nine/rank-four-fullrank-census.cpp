#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int H[16][16],eps[16],sigma[16],V[16],U[16];
uint32_t YM[33];
vector<pair<int,int>> YO[33];
uint64_t UM[2][2][33];
uint64_t Vcount[17],Ycount[17],weightCount[17],Ucount[17],VwithU[17],profile[17][17][29];
set<int> wt[13];
int minbit(uint32_t a){return a?countr_zero(a):99;}
uint32_t combine(uint32_t a,uint32_t b,int limit){
  uint32_t out=0;
  for(;b;b&=b-1)out|=a<<countr_zero(b);
  return out & ((1u<<(limit+1))-1);
}
uint64_t combineU(uint64_t a,uint64_t b,int limit){
  uint64_t out=0;
  for(;b;b&=b-1)out|=a<<countr_zero(b);
  return out & ((1ull<<(limit+1))-1);
}
void make(){
  for(int a=0;a<16;a++){
    int q= ((a&1)&& (a&2)) ^ ((a&4)&& (a&8)) ^ ((a>>2)&1) ^ ((a>>3)&1);
    sigma[a]=1-2*q;
    for(int x=0;x<16;x++)H[a][x]=1-2*(popcount(unsigned(a&x))&1);
  }
  assert(count(sigma,sigma+16,-1)==10);
  for(int x=0;x<16;x++) {
    for(int a=0;a<16;a++)eps[x]+=H[a][x]*sigma[a];
    assert(abs(eps[x])==4);eps[x]/=4;
    for(int a=0;a<16;a++)V[a]-=eps[x]*H[a][x];
  }
  for(int a=0;a<16;a++)assert(V[a]==-4*sigma[a]);
  for(int a=0;a<=16;a++)for(int b=0;a+b<=16;b++)for(int c=0;a+b+c<=16;c++){
    int d=16-a-b-c;
    int sy=-14*a-6*b+2*c+10*d;
    if(sy%16==0){
      YM[16+sy/16]|=1u<<(b+c);
      auto op=make_pair(b+c,c-b);
      auto &opts=YO[16+sy/16];
      if(find(opts.begin(),opts.end(),op)==opts.end())opts.push_back(op);
    }
    int su=-12*a-4*b+4*c+12*d;
    if(su%16==0)UM[1][0][16+su/16]|=1ull<<(2*(b+c));
  }
  for(int z=0;z<=16;z++)for(int p=0;p+z<=16;p++){
    int n=16-z-p, su=8*(p-n);
    if(su%16==0) {
      UM[0][0][16+su/16]|=1ull<<z;
      if(z)UM[0][1][16+su/16]|=1ull<<z;
    }
  }
  // Full affine rank eight of delta is forced. Below 9 points it is impossible.
  // Above 12 points we impose no ternary weight restriction here.
  wt[10]={130,157,166,169,172,175,184,211};
  wt[12]={129,132,135,138,141,144,147,150,153,156,159,162,165,168,171,174,177,180,183,186,189,192,195,198,201,204,207,210};
}
uint32_t Ms;
bool usedU;
void use_u(int zbits,int t,int w){
  if(zbits){
    int x=countr_zero((unsigned)zbits);
    zbits&=zbits-1;
    for(int a=0;a<16;a++)U[a]+=H[a][x];
    use_u(zbits,t,w);
    for(int a=0;a<16;a++)U[a]-=2*H[a][x];
    use_u(zbits,t,w);
    for(int a=0;a<16;a++)U[a]+=H[a][x];
    return;
  }
  int limit=56-4*t-2*minbit(Ms);
  uint64_t S=0, T=1;
  for(int a=1;a<16&&T;a++)if(sigma[a]<0)T=combineU(T,UM[1][0][16+U[a]],limit);
  for(uint64_t zz=UM[0][1][16+U[0]]&~3ull;zz;zz&=zz-1){
    int z0=countr_zero(zz);
    if(z0>limit||!T)break;
    uint64_t B=1ull<<z0;
    for(int a=1;a<16&&B;a++)if(sigma[a]>0){
      // E = radical plus the line spanned by a is a fully singular 5-space.
      // The total of zero coefficients in these two sectors must be >=4.
      uint64_t options=UM[0][0][16+U[a]];
      if(z0<4)options&=~((1ull<<(4-z0))-1);
      B=combineU(B,options,limit);
    }
    S|=combineU(B,T,limit);
  }
  bool pass=false;
  for(uint32_t z=Ms; z; z&=z-1){
    int m=countr_zero(z);
    int B=56-4*t-2*m;
    if((S>>B)&1){profile[t][w][m]++;pass=true;}
  }
  Ucount[t]+=pass;usedU=usedU||pass;
}
bool inner_product_12(int w,int flip){
  // 4m - 3S is the exact signed inner product <h,H delta>.
  array<bitset<193>,13> old{},nxt{};
  old[0].set(96);
  for(int a=0;a<16;a++){
    int lambda=-4*sigma[a];
    for(unsigned f=flip;f;f&=f-1){
      int x=countr_zero(f);
      lambda+=2*eps[x]*H[a][x];
    }
    assert(lambda%2==0&&abs(lambda)<=16);
    for(auto &b:nxt)b.reset();
    for(auto [n,imb]:YO[16+sigma[a]*V[a]])if(n<=12){
      int s=(lambda/2)*sigma[a]*imb;
      for(int j=0;j+n<=12;j++)if(old[j].any()){
        if(s>=0)nxt[j+n]|=old[j]<<s;
        else nxt[j+n]|=old[j]>>-s;
      }
    }
    old=nxt;
  }
  if(w==0)return old[12][96+28]||old[12][96+16]||old[12][96-8];
  if(w==1)return old[12][96-6];
  // w=3 requires 396, outside the global attainable interval [48-288,48+288].
  if(w==3)return false;
  // Keep any weights without an energy filter.
  return true;
}
void process(int t,int w,int zbits,int flip){
  Vcount[t]++;
  int limit=26-2*t;
  int lo=0;
  for(int a=0;a<16;a++)lo+=minbit(YM[16+sigma[a]*V[a]]);
  if(lo>limit)return;
  uint32_t S=1;
  for(int a=0;a<16 && S;a++)S=combine(S,YM[16+sigma[a]*V[a]],limit);
  Ms=0;
  for(;S;S&=S-1){
    int m=countr_zero(S);
    if((m-2*t)%4==0)Ms|=1u<<m;
  }
  if(!Ms)return;
  Ycount[t]++;
  for(S=Ms;S;S&=S-1){
    int m=countr_zero(S);
    if(m<9 || (m<=12 && !wt[m].count(156-m/2-3*w)))Ms^=1u<<m;
  }
  if(!Ms)return;
  weightCount[t]++;
  if((Ms>>12&1)&&!inner_product_12(w,flip))Ms^=1u<<12;
  if(!Ms)return;
  usedU=false;
  use_u(zbits,t,w);
  VwithU[t]+=usedU;
}
void gen(int x,int t,int w,int zbits,int fbits){
  if(x==16){process(t,w,zbits,zbits|fbits);return;}
  gen(x+1,t,w,zbits,fbits);
  if(t==13)return;
  for(int a=0;a<16;a++)V[a]+=eps[x]*H[a][x];
  gen(x+1,t+1,w,zbits|(1<<x),fbits);
  for(int a=0;a<16;a++)V[a]+=eps[x]*H[a][x];
  if(t<12)gen(x+1,t+2,w+1,zbits,fbits|(1<<x));
  for(int a=0;a<16;a++)V[a]-=2*eps[x]*H[a][x];
}
int main(){
  make();gen(0,0,0,0,0);
  set<int> distances;
  const uint64_t expectV[]={1,16,136,240,2900,0,1696,0,0,0,0,0,0,0};
  const uint64_t expectU[]={1,32,496,480,21280,0,7232,0,0,0,0,0,0,0};
  for(int t=0;t<=13;t++){
    assert(VwithU[t]==expectV[t] && Ucount[t]==expectU[t]);
    cout<<t<<' '<<Vcount[t]<<' '<<Ycount[t]<<' '<<weightCount[t]<<' '<<VwithU[t]<<' '<<Ucount[t]<<" profiles:";
    for(int w=0;w<=t/2;w++)for(int m=0;m<=26;m++)if(profile[t][w][m]){cout<<" ["<<w<<","<<m<<":"<<profile[t][w][m]<<"]";distances.insert(156-t-m/2);}
    cout<<endl;
  }
  assert(distances==set<int>({144,146,148}));
}
