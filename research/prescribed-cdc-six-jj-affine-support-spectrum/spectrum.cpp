#include "helpers.cpp"
struct LS{array<uint32_t,3> s{};auto operator<=>(LS const&)const=default;};
bool sub(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
bool hasLine(F f,int d,int s){
 int a=countr_zero(unsigned(s)),w[32],n=1;w[0]=0;
 for(int b=a+1;b<5;b++)if(s>>b&1){
  int bit=(a<4?(1<<a):0)^(b<4?(1<<b):0);
  int delta=((d&1)?bit:0)|((d&2)?bit<<4:0);
  for(int j=0;j<n;j++)w[n+j]=w[j]^delta;
  n*=2;
 }
 bool ok=false;
 each(f,[&](int u){if(ok)return;for(int i=1;i<n;i++)if(!f.has(u^w[i]))return;ok=true;});
 return ok;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initC();
 vector<F> all;set<F> low16;ifstream in(argv[1]);F f;
 int c;while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++)in>>c;
  if(support(f)!=31||hats(f)||cabs(f))continue;
  if(tr(f,tau)!=f)abort();
  all.push_back(f);if(f.size()==16)for(int p=0;p<120;p++)low16.insert(tr(f,pl[p]));
 }
 uint64_t n[2]{},m3[2]{},m4[2]{},double4[2]{};set<LS>P[2],C[2];
 map<array<uint8_t,3>,int>D[2];
 for(auto f:all){
  bool has=any_of(low16.begin(),low16.end(),[&](F g){return sub(g,f);});
  ++n[has];LS a{};
  for(int d=1;d<4;d++)for(int s=1;s<32;s++)if(popcount(unsigned(s))>=2&&hasLine(f,d,s))a.s[d-1]|=1u<<s;
  array<uint8_t,3>k{};
  for(int s=1;s<32;s++)if(popcount(unsigned(s))==4)for(int i=0;i<3;i++)k[i]+=(a.s[i]>>s)&1;
  m4[has]+=k[0]+k[1]+k[2]>0;double4[has]+=k[0]+k[1]+k[2]>=2;++D[has][k];
  if(C[has].insert(a).second)for(int p=0;p<120;p++){
   LS z;
   for(int i=0;i<3;i++)for(unsigned m=a.s[i];m;m&=m-1)z.s[i]|=1u<<pm[p][countr_zero(m)];
   P[has].insert(z);
  }
 }
 for(int t=0;t<2;t++){
  cerr<<"contains leaf "<<t<<" canonical counts "<<n[t]<<", hasfour "<<m4[t]<<", double "<<double4[t]<<", spectra canon "<<C[t].size()<<", literal "<<P[t].size()<<endl;
  for(auto[a,k]:D[t])cerr<<unsigned(a[0])<<" "<<unsigned(a[1])<<" "<<unsigned(a[2])<<" "<<k<<endl;
  for(auto a:P[t])cout<<t<<" "<<hex<<a.s[0]<<" "<<a.s[1]<<" "<<a.s[2]<<dec<<endl;
 }
}
