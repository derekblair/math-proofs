#include "helpers.cpp"
#include <random>
struct D{array<U,8> f;int A,B;};
vector<D> readset(char const* path){
 D f;ifstream in(path);vector<D>A;
 while(in>>hex>>f.f[0]>>f.f[1]>>f.f[2]>>f.f[3]>>f.f[4]>>f.f[5]>>f.f[6]>>f.f[7]){
  in>>dec>>f.A>>f.B;A.push_back(f);
 }return A;
}
constexpr int N=12;
struct Index {
 array<int,16>pos;
 vector<vector<unsigned>> boxes;
 vector<unsigned> zeta;
 unsigned key(D const&q){
  unsigned n=0;for(int i=0;i<16;i++)n|=((q.f[pos[i]/64]>>(pos[i]%64))&1)<<i;return n;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 auto A=readset(argv[1]),B=readset(argv[2]);
 array<Index,N> I;
 mt19937 rng(8751311);
 array<int,512>coord;for(int i=0;i<512;i++)coord[i]=i;
 for(int j=0;j<N;j++){
  if(j%3==0)shuffle(coord.begin()+256,coord.end(),rng);
  if(j%3==1)shuffle(coord.begin(),coord.begin()+256,rng);
  if(j%3==2)shuffle(coord.begin(),coord.end(),rng);
  auto p=j%3==0?coord.begin()+256:coord.begin();
  auto &n=I[j];copy(p,p+16,n.pos.begin());
  n.boxes.resize(65536);n.zeta.resize(65536);
  for(int i=0;i<A.size();i++){int q=n.key(A[i]);n.boxes[q].push_back(i);++n.zeta[q];}
  for(int b=0;b<16;b++)for(int w=0;w<65536;w++)if(w>>b&1)n.zeta[w]+=n.zeta[w^(1<<b)];
 }
 int smallB[257]{};fill(begin(smallB),end(smallB),257);
 for(auto const&a:A)smallB[a.A]=min(smallB[a.A],a.B);
 for(int i=1;i<=256;i++)smallB[i]=min(smallB[i],smallB[i-1]);
 uint64_t bad=0,checks=0,cloud=0,filtered=0,maxshort=0;
 for(auto const&y:B){
  if(smallB[256-y.A]+y.B>256){++filtered;continue;}
  int bi=-1,bs=0;unsigned low=A.size()+1;
  for(int j=0;j<N;j++){
   unsigned q=65535^I[j].key(y),n=I[j].zeta[q];
   if(n<low)low=n,bi=j,bs=q;
  }
  ++checks;cloud+=low;maxshort=max(maxshort,uint64_t(low));
  bool fail=false;size_t who=0;
  for(unsigned u=bs;;u=(u-1)&bs){
   for(auto h:I[bi].boxes[u]){
    auto const&x=A[h];if(x.A+y.A>256||x.B+y.B>256)continue;
    bool match=false;for(int k=0;k<8;k++)if(x.f[k]&y.f[k]){match=true;break;}
    if(!match){fail=true;who=h;break;}
   }
   if(fail||!u)break;
  }
  if(fail&&bad++<12){
   for(U n:A[who].f)cout<<hex<<n<<" ";cout<<"vs ";for(U n:y.f)cout<<hex<<n<<" ";cout<<dec<<A[who].A<<","<<A[who].B<<" "<<y.A<<","<<y.B<<endl;
  }
 }
 cout<<"indexed overlap-one terminal "<<A.size()<<" x "<<B.size()<<"; filtered by sizes "<<filtered<<", sparse queries "<<checks<<", shortlist sum "<<cloud<<", max "<<maxshort<<", residual "<<bad<<endl;
}
