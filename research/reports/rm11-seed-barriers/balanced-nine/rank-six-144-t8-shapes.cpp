#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using W=array<int,64>;
array<U,63> hyper;
int N=64;
struct Rep{U x,s;W basis;};
W order(U x){
 W a{};a[0]=countr_zero(x);
 U seen=1ull<<a[0];
 for(int d=1;d<N;d*=2){
  int b=-1,cnt=-1;
  for(U Q=x&~seen;Q;Q&=Q-1){
   int v=countr_zero(Q)^a[0],score=0;
   for(int i=0;i<d;i++)score+=(x>>(a[i]^v))&1;
   if(score>cnt){cnt=score;b=v;}
  }
  assert(b>0);
  for(int i=0;i<d;i++){a[d+i]=a[i]^b;seen|=1ull<<a[d+i];}
 }
 return a;
}
bool equiv(const Rep& r,U x,U s){
 W image{},phase{};
 auto rec=[&](auto&& self,int d,U seen)->bool{
  if(d==N)return true;
  for(U m=x&~seen;m;m&=m-1){
   int z=countr_zero(m),b=z^image[0];
   int corr=((s>>z)^(r.s>>r.basis[d]))&1;
   corr^=phase[0];
   bool good=true;U add=0;
   for(int i=0;i<d;i++){
    int j=image[i]^b,k=r.basis[d+i];
    if(((x>>j)^(r.x>>k))&1){good=false;break;}
    int q=phase[i]^corr;
    if((x>>j&1)&&(((s>>j)^(r.s>>k)^q)&1)){good=false;break;}
    image[d+i]=j;phase[d+i]=q;add|=1ull<<j;
   }
   if(good&&self(self,2*d,seen|add))return true;
  }
  return false;
 };
 for(U m=x;m;m&=m-1){
  image[0]=countr_zero(m);phase[0]=((s>>image[0])^(r.s>>r.basis[0]))&1;
  if(rec(rec,1,1ull<<image[0]))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc==2)N=atoi(argv[1]);assert(N==4||N==8||N==16||N==32||N==64);
 for(int a=1;a<N;a++)for(int i=0;i<N;i++)if(popcount(unsigned(a&i))%2)hyper[a-1]|=1ull<<i;
 map<vector<int>,vector<Rep>> bank;
 int n=0,rep=0;
 for(U x,s;cin>>x>>s;){
  assert((x&s)==s);int size=popcount(x);
  vector<int> H,S;
  for(int i=0;i<N-1;i++){auto a=hyper[i];H.push_back(min(popcount(x&a),size-popcount(x&a)));}
  for(int a=0;a<N;a++){
   U u=s^(a?hyper[a-1]:0);
   // Total ternary support invariant; character may permute these absolute magnitudes.
   S.push_back(abs(size-2*popcount(x&u)));
  }
  sort(H.begin(),H.end());sort(S.begin(),S.end());
  H.insert(H.end(),S.begin(),S.end());
  auto &B=bank[H];bool yes=false;
  for(auto &y:B)if(equiv(y,x,s)){yes=true;break;}
  if(!yes){B.push_back({x,s,order(x)});rep++;}
  n++;
 }
 cerr<<n<<" signed shapes, "<<rep<<" equivalence classes\n";
 for(auto &[h,L]:bank)for(auto a:L)cout<<a.x<<' '<<a.s<<'\n';
}
