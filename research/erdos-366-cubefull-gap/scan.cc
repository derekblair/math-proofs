#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using I=__uint128_t;
using U=uint64_t;
std::string dec(I x){
 if(!x)return "0";
 std::string s;
 while(x){s.push_back(char('0'+x%10));x/=10;}
 std::reverse(s.begin(),s.end());return s;
}
I parse(const std::string&s){
 I x=0;for(char a:s){assert('0'<=a&&a<='9');x=10*x+a-'0';}return x;
}
I powi(U a,int e){I x=1;while(e--)x*=a;return x;}
U root(I x,int e){
 long double y=std::pow((long double)x,1.0L/e);
 U h=U(y);
 while(powi(h+1,e)<=x)++h;
 while(powi(h,e)>x)--h;
 return h;
}
U mix(U a){
 a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;
 a^=a>>27;a*=0x94d049bb133111ebULL;
 return a^(a>>31);
}
#ifndef BLOOM_BITS
#define BLOOM_BITS 28
#endif
static_assert(BLOOM_BITS >= 20 && BLOOM_BITS <= 31);
constexpr int BITS=BLOOM_BITS;
constexpr U MASK=(1ULL<<BITS)-1;
struct Bloom{
 std::vector<U> v=std::vector<U>((MASK+1)/64);
 void on(U h){h&=MASK;v[h>>6]|=1ULL<<(h&63);}
 bool test(U h)const{h&=MASK;return (v[h>>6]>>(h&63))&1;}
 static U hash(I x){return mix(U(x)^mix(U(x>>64)));}
 void insert(I x){U h=hash(x);on(h);on(h>>BITS);}
 bool maybe(I x)const{U h=hash(x);return test(h)&&test(h>>BITS);}
};
constexpr std::array<U,15> SMALL={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
bool admissible(I n){
 for(U p:SMALL)if(n%p==0&&n%(p*p*p)!=0)return false;
 return true;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 auto start=std::chrono::steady_clock::now();
 I L=parse(argv[1]),R=parse(argv[2]);assert(1<=L&&L<R);
 // Enumerate cubefull endpoints in [L,R].
 U B=root(R,4),D=root(R,5);
 std::vector<bool> sf(B+1,true),comp(B+1,false);
 for(U a=2;a<=B;a++)if(!comp[a]){
  for(U b=2*a;b<=B;b+=a)comp[b]=true;
  if(a*a<=B)for(U b=a*a;b<=B;b+=a*a)sf[b]=false;
 }
 std::vector<std::pair<I,bool>> params;
 for(U d=1;d<=D;d++)if(sf[d]){
  I dc=powi(d,5);U bmax=root(R/dc,4);
  for(U b=1;b<=bmax;b++)if(sf[b]&&std::gcd(b,d)==1){
   I c=dc*powi(b,4);params.push_back({c,bool(c&1)});
  }
 }
 std::cerr<<"coefficient roster "<<params.size()<<std::endl;
 auto lower=[&](I c){return root((L-1)/c,3)+1;};
 auto upper=[&](I c){return root(R/c,3);};
 std::vector<I> odd_to_even;
 Bloom sieve;
 U parsed_odd=0;
 for(auto [c,odd]:params)if(odd){
  U lo=lower(c),hi=upper(c);
  for(int side:{-1,1}){
   U residue=(side==1 ? -U(c) : U(c))&7;
   U a=lo+((residue-lo)&7);
   for(;a<=hi;a+=8){
    I n=c*powi(a,3);
    assert(n>=L&&n<=R&&(n&1));
    I m=side==1?n+1:n-1;
    assert((m&7)==0);
    if(m<L||m>R)continue;
    ++parsed_odd;
    if(!admissible(m))continue;
    I key=m>>3;
    sieve.insert(key);odd_to_even.push_back(key);
   }
  }
 }
 std::cerr<<"odd candidates "<<parsed_odd<<" retained "<<odd_to_even.size()<<std::endl;
 std::sort(odd_to_even.begin(),odd_to_even.end());
 odd_to_even.erase(std::unique(odd_to_even.begin(),odd_to_even.end()),odd_to_even.end());
 U parsed_even=0,maybe=0,hits=0;
 for(auto [c,odd]:params){
  U lo=lower(c),hi=upper(c),step=odd?2:1;
  if(odd&&lo%2)++lo;
  for(U a=lo;a<=hi;a+=step){
   I n=c*powi(a,3);assert(n>=L&&n<=R&&(n&7)==0);
   ++parsed_even;
   I key=n>>3;
   if(!sieve.maybe(key))continue;
   ++maybe;
   if(std::binary_search(odd_to_even.begin(),odd_to_even.end(),key)){
    std::cout<<"even endpoint "<<dec(n)<<std::endl;++hits;
   }
  }
 }
 double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 std::cout<<"bound "<<dec(L)<<" "<<dec(R)<<" odd "<<parsed_odd<<" unique keys "<<odd_to_even.size()
          <<" even "<<parsed_even<<" matches "<<hits<<" Bloom candidates "<<maybe<<" seconds "<<sec<<"\n";
 return 0;
}
