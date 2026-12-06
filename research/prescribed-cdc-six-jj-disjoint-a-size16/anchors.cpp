#define ONE_CROSS_LIB
#include "helpers.cpp"
#include <sstream>
#include <random>
F anchors4(F f,int d,int r){
 int s=31^(1<<r),a=countr_zero(unsigned(s)),w[8]{},n=1;
 for(int b=a+1;b<5;b++)if(s>>b&1){
  int bit=(a<4?1<<a:0)^(b<4?1<<b:0);
  int delta=((d&1)?bit:0)|((d&2)?bit<<4:0);
  for(int j=0;j<n;j++)w[n+j]=w[j]^delta;n*=2;
 }
 F R{};
 each(f,[&](int z){for(int i=1;i<n;i++)if(!f.has(z^w[i]))return;R.set(z);});return R;
}
int add(int basis[10],int v){
 for(int k=9;k>=0;k--)if(v>>k&1){
  if(basis[k])v^=basis[k];else{basis[k]=v;return 1;}
 }
 return 0;
}
int rem(int const basis[10],int v){
 for(int k=9;k>=0;k--)if(basis[k]&&(v>>k&1))v^=basis[k];
 return v;
}
int oldTo(int s,int m){int q=(1<<m)-1;return (s&q)|((s&~q)<<1);}
uint16_t prod16(unsigned a,unsigned b){
 unsigned out=0;if(popcount(a)>popcount(b))swap(a,b);
 if(popcount(a)+popcount(b)>16)return 65535;
 for(;a;a&=a-1)out|=xs[countr_zero(a)][b];
 return out;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initJ();
 vector<F> fs;F f;ifstream in(argv[1]);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3])fs.push_back(f);
 if(fs.size()!=17595)return 3;
 ifstream in0(argv[2]);string s;getline(in0,s);int a=stoi(s);if(fs[a].size()<16)abort();
 getline(in0,s);
 vector<int> Q[2];
 for(int i=0;i<2;i++){
  getline(in0,s);int j;istringstream row(s);while(row>>j)Q[i].push_back(j);
 }
 vector<array<F,15>> defs[2];
 for(int i=0;i<2;i++)for(int j:Q[i]){
  array<F,15> z;
  for(int d=1;d<=3;d++)for(int r=0;r<5;r++)z[(d-1)*5+r]=anchors4(fs[j],d,r);
  defs[i].push_back(z);
 }
 int shift[2][2][15][3]{};
 int pal[2][4]{{0,2,1,3},{0,3,1,2}},tauP[4]{0,1,3,2};
 for(int m=0;m<2;m++)for(int d=1;d<=3;d++)for(int r=0;r<5;r++){
  int u=oldTo(31^(1<<r),m+2),a=countr_zero(unsigned(u)),k=0;
  for(int j=a+1;j<6;j++)if(u>>j&1){
   int pattern=(a<5?1<<(2*a):0)^(j<5?1<<(2*j):0);
   int slot=(d-1)*5+r;shift[m][0][slot][k]=pattern*pal[m][d];
   shift[m][1][slot][k++]=pattern*tauP[pal[m][d]];
  }
  if(k!=3)abort();
 }
 int len=(Q[1].size()+63)/64;
 vector<U> notSolved(Q[0].size()*len,~0ull);
 if(Q[1].size()%64)for(int k=0;k<Q[0].size();k++)notSolved[k*len+len-1]=(1ull<<(Q[1].size()%64))-1;
 vector<int> A;each(fs[a],[&](int z){A.push_back(colJ[0][0][z]);});
 uint64_t count=0,derived=0,covers=0;int bases=0;
 for(int x=0;x<15;x++)for(int y=0;y<15;y++)for(int t=0;t<2;t++){
  int basis[10]{},d=0;
  for(int k:shift[0][t][x])d+=add(basis,k);
  for(int k:shift[1][t][y])d+=add(basis,k);
  if(d!=6)continue;
  ++bases;
  int rm[1024]{};
  for(int k=0;k<1024;k++){
   int f=rem(basis,k),v=0,i=0;
   for(int j=0;j<10;j++)if(!basis[j])v|=(f>>j&1)<<i++;
   rm[k]=v;
  }
  unsigned uA=0,needB=0;
  for(int v:A)uA|=1u<<rm[v];
  for(int i=0;i<256;i++)needB|=1u<<rm[colJ[1][1][i]];
  map<uint16_t,vector<int>> H[2];
  for(int i=0;i<2;i++)for(int j=0;j<Q[i].size();j++){
   unsigned h=0;
   each(defs[i][j][i==0?x:y],[&](int w){int z=colJ[2+i][i][w];h|=1u<<rm[t?tauJ[z]:z];});
   if(h)H[i][h].push_back(j);
  }
  for(auto const&[hc,cs]:H[0]){
   unsigned left=prod16(uA,hc);
   vector<U> v(len);
   for(auto const&[hd,ds]:H[1]){
    ++count;
    if(needB&~prod16(left,hd))continue;
    covers+=uint64_t(cs.size())*ds.size();
    for(int j:ds)v[j>>6]|=1ull<<(j&63);
   }
   for(int j:cs)for(int i=0;i<len;i++)notSolved[j*len+i]&=~v[i];
  }
 }
 ofstream outf(argv[3],ios::binary);outf.write(reinterpret_cast<char const*>(notSolved.data()),notSolved.size()*sizeof(U));
 uint64_t n=uint64_t(Q[0].size())*Q[1].size(),bad=0;
 for(U v:notSolved)bad+=popcount(v);
 cout<<"General anchored rank-six head "<<a<<" ACD "<<n<<" bases "<<bases<<" type pairs "<<count
     <<", proofs with multiplicity "<<covers<<", solves "<<n-bad<<" residual "<<bad<<endl;
}
