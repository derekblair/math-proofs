#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct S{U f,b; auto operator<=>(const S&) const=default;};
struct K{U a,b; bool operator==(const K&)const=default;};
size_t mix(U h,U q){return h^(q+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2));}
struct Hash{size_t operator()(S s)const{return mix(s.f,s.b);} size_t operator()(K s)const{return mix(s.a,s.b);}};
int P[24][4],bits[24][16],profil[24][64],palette[3][64],permInv[24];
vector<S> O;
vector<vector<S>> V;
unordered_map<S,int,Hash> IDs;
unordered_map<K,U,Hash> memo;

void init(){
 array<int,4>b={0,1,2,3};int t=0;
 do {
  for(int i=0;i<4;i++)P[t][i]=b[i];
  for(int z=0;z<16;z++)for(int i=0;i<4;i++)if(z>>i&1)bits[t][z]|=1<<b[i];
  for(int z=0;z<64;z++){
   int v[4]={z&3,(z>>2)&3,(z>>4)&3,0};v[3]=1^v[0]^v[1]^v[2];
   int u[4]={};for(int i=0;i<4;i++)u[b[i]]=v[i];
   profil[t][z]=u[0]+4*u[1]+16*u[2];
  }
  t++;
 }while(next_permutation(b.begin(),b.end()));
 for(int t=0;t<24;t++)for(int p=0;p<24;p++){
  bool good=true;for(int j=0;j<4;j++)if(P[t][P[p][j]]!=j)good=false;
  if(good)permInv[t]=p;
 }
 int c[3][4]={{0,1,2,3},{0,2,1,3},{0,3,2,1}};
 for(int p=0;p<3;p++)for(int z=0;z<64;z++)
  palette[p][z]=c[p][z&3]+4*c[p][z>>2&3]+16*c[p][z>>4&3];
}
U conv(U a,U b){
 if(popcount(a)+popcount(b)>64)return ~U(0);
 U z=0;
 for(;a;a&=a-1)for(U p=b;p;p&=p-1)z|=U(1)<<(countr_zero(a)^countr_zero(p));
 return z;
}
U trans(U a,int p){U z=0;for(;a;a&=a-1)z|=U(1)<<palette[p][countr_zero(a)];return z;}
U color(U a,U b){
 if(a>b)swap(a,b);
 if(auto it=memo.find({a,b});it!=memo.end())return it->second;
 U q=conv(trans(a,1),trans(b,2))|conv(trans(a,2),trans(b,1));
 memo[{a,b}]=q;
 return q;
}
S rpt(S a,int p){
 S z{};
 for(U q=a.f;q;q&=q-1)z.f|=U(1)<<profil[p][countr_zero(q)];
 for(int q=0;q<16;q++)z.b|=((a.b>>(3*q))&7)<<(3*bits[p][q]);
 return z;
}
int digits(U a,int i){return a>>(3*i)&7;}
S product(S a,S b,U f){
 S z{f,0};
 for(int m=1;m<16;m++)z.b|=U(min({4,digits(a.b,m)+digits(b.b,m),1+digits(a.b,15^m)+digits(b.b,15^m)}))<<(3*m);
 return z;
}
bool robust(S a,S b){
 for(int m=1;m<15;m++)if(digits(a.b,m)+digits(b.b,m)<4)return false;
 return true;
}
int canonical(S a,S &z){
 z=a;int t=0;
 for(int p=1;p<24;p++){auto q=rpt(a,p);if(q<z){z=q;t=p;}}
 return t;
}
void witness(int i,int j,int p){
 auto a=O[i],b=rpt(O[j],p);
 cout<<"ROBUST NEGATIVE quotient leaf-space types "<<i<<" "<<j<<" permutation "<<p<<" colors "<<hex<<a.f<<","<<b.f<<" cuts "<<a.b<<","<<b.b<<dec<<endl;
}
int add(S a){
 S z;canonical(a,z);
 if(auto it=IDs.find(z);it!=IDs.end())return it->second;
 int j=O.size();IDs[z]=j;
 O.push_back(z);V.push_back({});
 for(int k=0;k<24;k++){auto q=rpt(z,k);if(find(V[j].begin(),V[j].end(),q)==V[j].end())V[j].push_back(q);}
 for(int i=0;i<=j;i++)
  if(popcount(O[i].f)+popcount(O[j].f)<=64)
  for(int p=0;p<24;p++){
   auto z=rpt(O[i],p);
   if(!(z.f&O[j].f)&&robust(z,O[j])){witness(j,i,p);return -1;}
  }
 return j;
}

int main(){
 init();
 vector<S> have;unordered_map<U,U> source;string x,c;
 while(cin>>x>>c){
  S z{stoull(x,nullptr,16),0};for(int m=0;m<16;m++)z.b|=U(c[m]-'0')<<(3*m);
  have.push_back(z);source[z.f]=z.b;
 }

 long long bad=0,ones=0,twos=0;set<pair<U,U>>orders;
 for(int i=0;i<have.size();i++)for(int j=0;j<=i;j++){
   vector<S> orb;
   for(int p=0;p<24;p++){auto T=rpt(have[j],p);if(find(orb.begin(),orb.end(),T)==orb.end())orb.push_back(T);}
   for(S b:orb){
    S a=have[i];if(a.f&b.f)continue;
    unsigned exp=0;bool ok=true;
    for(int m=1;m<15&&ok;m++){
      int q=digits(a.b,m)+digits(b.b,m);
      if(q>=4)continue;
      if(q<3){ok=false;break;}
      if(popcount(unsigned(m))==1)exp|=m;
      else if(popcount(unsigned(m))==3)exp|=15^m;
      else ok=false;
    }
    if(ok && popcount(exp)<=2){bad++;ones+=popcount(exp)==1;twos+=popcount(exp)==2; orders.emplace(a.f,b.f);if(bad<=8)cout<<hex<<a.f<<" "<<a.b<<" "<<b.f<<" "<<b.b<<" marks "<<exp<<dec<<endl;}
   }
 }
 cout<<"relaxed robust disjoint "<<bad<<" (one/two exceptional "<<ones<<"/"<<twos<<") flux pairs "<<orders.size()<<endl;
}
