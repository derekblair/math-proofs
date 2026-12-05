#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using F=pair<U,U>;
U shift(U a,int j){
 if(j&1)a=((a&0x5555555555555555ull)<<1)|((a>>1)&0x5555555555555555ull);
 if(j&2)a=((a&0x3333333333333333ull)<<2)|((a>>2)&0x3333333333333333ull);
 if(j&4)a=((a&0x0f0f0f0f0f0f0f0full)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0full);
 if(j&8)a=((a&0x00ff00ff00ff00ffull)<<8)|((a>>8)&0x00ff00ff00ff00ffull);
 if(j&16)a=((a&0x0000ffff0000ffffull)<<16)|((a>>16)&0x0000ffff0000ffffull);
 if(j&32)a=(a<<32)|(a>>32);return a;
}
U sum(U a,U b){if(popcount(a)>popcount(b))swap(a,b);U o=0;for(;a;a&=a-1)o|=shift(b,countr_zero(a));return o;}
int ell;
U flipmask=0;
U flip(U a){return (a&~(flipmask|(flipmask<<1)))|((a&flipmask)<<1)|((a&(flipmask<<1))>>1);}
F join(F a,F b,U A,U B){U d=sum(a.second,B);return {d|flip(d),sum(a.first,B)|sum(b.first,A)};}
bool sub(F a,F b){return !(a.first&~b.first)&&!(a.second&~b.second);}
int supp(F a){int s=0;for(int t=0;t<2;t++)for(U z=t?a.second:a.first;z;z&=z-1){
  int w=countr_zero(z)>>1;s|=w|((t^(popcount(unsigned(w))&1))<<5);
 }return s;}
struct Member{F f;U v;int s;};
struct State{Member p;vector<Member> O;bool live;};
vector<State>A;
array<vector<pair<int,int>>,64>S;
struct Hash { size_t operator()(F const&z)const { return z.first*0xfa12345aabbffd11ULL ^ std::rotl(z.second,27); } };
unordered_set<F,Hash> seen;
vector<array<array<int,64>,2>>relabel;
uint64_t joins=0;
void push(F const&z,int sup){
 if(!seen.insert(z).second)return;
 assert(supp(z)==sup);
 for(auto [i,j]:S[sup])if(A[i].live&&sub(A[i].O[j].f,z))return;
 set<F> q;
 for(auto &m:relabel){
  F b{};
  for(U u=z.first;u;u&=u-1)b.first|=1ULL<<m[0][countr_zero(u)];
  for(U u=z.second;u;u&=u-1)b.second|=1ULL<<m[1][countr_zero(u)];
  q.insert(b);
 }
 for(auto [i,j]:S[sup])if(A[i].live&&sub(z,A[i].O[j].f))A[i].live=false;
 int i=A.size();vector<Member>B;
 for(auto const& b:q){
  int t=supp(b);seen.insert(b);S[t].push_back({i,B.size()});B.push_back({b,flip(b.second),t});
 }
 A.push_back({B[0],move(B),true});
}
int main(int argc,char**argv){
 assert(argc==3);int r=stoi(argv[1]);assert(r>=1&&r<=3);seen.reserve(900000);ell=(1<<r)-1;uint64_t maxj=stoull(argv[2]);
 for(int i=0;i<32;i++)if(popcount(unsigned(i&ell))&1)flipmask|=1ULL<<(2*i);
 array<int,6>p{0,1,2,3,4,5};do{
  bool ok=true;for(int i=0;i<6;i++)if((i<r)!=(p[i]<r))ok=false;if(!ok)continue;
  array<array<int,64>,2>x{};
  for(int u=0;u<2;u++)for(int w=0;w<32;w++){
   int q=w|((u^(popcount(unsigned(w))&1))<<5),v=0;
   for(int j=0;j<6;j++)if(q>>j&1)v|=1<<p[j];
   for(int b=0;b<2;b++)x[u][2*w+b]=2*(v&31)+b;
  }
  relabel.push_back(x);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<6;i++){
  int w=(1<<i)&31;push({1ULL<<(i<r),1ULL<<(2*w)},1<<i);
 }
 for(int i=0;i<A.size();i++){
  if(i%100==0)cout<<"i "<<i<<" history "<<A.size()<<" seen "<<seen.size()<<" joins "<<joins<<endl;
  if(!A[i].live)continue;
  Member a=A[i].p;
  for(int j=0;j<=i&&A[i].live;j++)if(A[j].live){
   auto O=A[j].O;
   for(auto &b:O){
    if(!A[i].live||!A[j].live)break;
    if(joins==maxj||A.size()>100000){cout<<"UNKNOWN "<<joins<<" history "<<A.size()<<endl;return 3;}
    ++joins;push(join(a.f,b.f,a.v,b.v),a.s|b.s);
   }
  }
 }
 array<int,7>Counts{};vector<Member> full,canon;
 int mD=65,mE=65,fD=65,fE=65;uint64_t terminal=0;
 ofstream o("COND"+to_string(r)+".out");
 for(auto &x:A)if(x.live){
  Counts[popcount(unsigned(x.p.s))]++;
  o<<hex<<x.p.f.first<<" "<<x.p.f.second<<dec<<" "<<x.p.s<<" "<<x.O.size()<<"\n";
  if(x.p.s==63){
   mD=min(mD,popcount(x.p.f.first));mE=min(mE,popcount(x.p.f.second));
   canon.push_back(x.p);for(auto b:x.O)full.push_back(b);
  }
 }
 for(auto a:canon)for(auto b:full){
  auto z=join(a.f,b.f,a.v,b.v);fD=min(fD,popcount(z.first));fE=min(fE,popcount(z.second));terminal++;
 }
 cout<<"COMPLETE r "<<r<<" joins "<<joins<<" states ";for(int i=1;i<=6;i++)cout<<Counts[i]<<" ";
 cout<<" full "<<canon.size()<<"/"<<full.size()<<" min D/E "<<mD<<"/"<<mE<<" full/full "<<fD<<"/"<<fE<<" via "<<terminal<<endl;
}
