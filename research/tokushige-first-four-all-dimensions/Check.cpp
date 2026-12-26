#include <array>
#include <vector>
#include <set>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <cstdint>
using U=std::uint32_t;using I=std::uint64_t;
std::array<std::array<int,4>,27> ds;
std::array<std::array<I,3>,28> weight;
std::array<std::vector<U>,27> lacks;
std::array<I,28> sup;
int maxs=0;
void counts(int i,U bits,int k){
 if(i==27){sup[k]++;maxs=std::max(maxs,k);return;}
 counts(i+1,bits,k);
 for(auto a:lacks[i])if((bits&a)==a)return;
 counts(i+1,bits|(1u<<i),k+1);
}
bool balanced(std::vector<int> const&v){
 int p=v.size()/3;
 int col[6];for(int i=0;i<3*p;i++)col[i]=i/p;
 do{
  bool good=true;
  for(int j=1;j<4;j++){
   int scores[3]={};
   for(int i=0;i<3*p;i++)scores[(col[i]+3-ds[v[i]][j])%3]++;
   if(scores[0]!=p||scores[1]!=p){good=false;break;}
  }
  if(good)return true;
 }while(std::next_permutation(col,col+3*p));
 return false;
}
std::set<U> tr,six;
void find(std::vector<int>&v,int start,int total,U bits){
 if(!v.empty()){
  if(v.size()==3&&total==6&&tr.count(bits))return;
  if(v.size()>3&&total==6)for(U t:tr)if((t&bits)==t)return;
 }
 if(int(v.size())==total){
  if(balanced(v))(total==3?tr:six).insert(bits);
  return;
 }
 for(int i=start;i<=27-(total-int(v.size()));i++){
  v.push_back(i);find(v,i+1,total,bits|(1u<<i));v.pop_back();
 }
}
void populate(U x){
 int i=31-__builtin_clz(x);
 lacks[i].push_back(x^(1u<<i));
}
void print(){
 I n=0, w=0;
 for(int s=0;s<=27;s++)if(sup[s]){
  std::cout<<s<<' '<<sup[s]<<' '<<sup[s]*weight[s][1]<<'\n';
  n+=sup[s];w+=sup[s]*weight[s][1];
 }
 std::cout<<"max "<<maxs<<" supports "<<n<<" profiles n=1 mod3 "<<w<<'\n';
}

std::array<std::array<int,27>,54> sym;
I reps=0, profiles=0, weighted=0, nr=0;
std::array<I,19> bylen{};
std::vector<int> typ,mul;
int vcnt[4][3], lower[4], upper[4];
bool color(int j,int rem){
 nr++;
 if(j==int(typ.size()))return true;
 int m=mul[j],t=typ[j];
 for(int c=0;c<(j==0?1:3);c++)for(int b=c;b<(m==2?3:c+1);b++){
  for(int k=0;k<4;k++){
   vcnt[k][(c+3-ds[t][k])%3]++;
   if(m==2)vcnt[k][(b+3-ds[t][k])%3]++;
  }
  bool ok=true;int remain=rem-m;
  for(int k=0;k<4;k++){
   int deficit=0;
   for(int u=0;u<3;u++){if(vcnt[k][u]>upper[k])ok=false;deficit+=std::max(0,lower[k]-vcnt[k][u]);}
   if(deficit>remain)ok=false;
  }
  if(ok&&color(j+1,remain))return true;
  for(int k=0;k<4;k++){
   vcnt[k][(c+3-ds[t][k])%3]--;
   if(m==2)vcnt[k][(b+3-ds[t][k])%3]--;
  }
 }
 return false;
}
void mult(int j,int s){
 if(j==int(typ.size())){
  if(s%3!=1)return;
  ++profiles; ++bylen[s];
  int k=(s-1)/3;
  for(int i=0;i<4;i++){lower[i]=std::max(0,k-i);upper[i]=std::min(s,k+i+1);}
  for(auto&q:vcnt)for(int&x:q)x=0;
  if(!color(0,s)){
   std::cout<<"FAIL ";for(int i=0;i<j;i++)std::cout<<typ[i]<<":"<<mul[i]<<' ';
   std::cout<<std::endl; std::exit(2);
  }
  return;
 }
 for(int m:{1,2}){mul[j]=m;mult(j+1,s+m);}
}
void check(U bits,int cardinality){
 if(cardinality==0)return;
 assert(cardinality<=9);
 std::set<U> orbit;
 for(auto&f:sym){
  U mask=0;
  for(U k=bits;k;k&=k-1)mask|=1u<<f[__builtin_ctz(k)];
  if(mask<bits)return;
  orbit.insert(mask);
 }
 reps++; weighted+=orbit.size()*weight[cardinality][1];
 typ.clear();
 for(U k=bits;k;k&=k-1)typ.push_back(__builtin_ctz(k));
 mul.resize(cardinality);
 mult(0,0);
}
void enum2(int i,U bits,int c){
 if(i==27){sup[c]++;check(bits,c);return;}
 enum2(i+1,bits,c);
 for(auto a:lacks[i])if((bits&a)==a)return;
 enum2(i+1,bits|(1u<<i),c+1);
}
int main(){
 for(int i=0;i<27;i++)ds[i]={0,i%3,(i/3)%3,i/9};
 for(int a=0;a<27;a++)for(int s=0;s<2;s++)for(int b=0;b<27;b++){
  int j=0;
  for(int k=3;k>=1;k--)j=3*j+(3+(s?-ds[b][k]:ds[b][k])+ds[a][k])%3;
  sym[2*a+s][b]=j;
 }
 weight[0]={1,0,0};
 for(int i=1;i<=27;i++)for(int r=0;r<3;r++)weight[i][r]=weight[i-1][(r+1)%3]+weight[i-1][(r+2)%3];
 std::vector<int> temp;find(temp,0,3,0);assert(tr.size()==63);
 find(temp,0,6,0);assert(six.size()==6858);
 for(auto line:tr)populate(line);
 for(auto sub:six)populate(sub);
 enum2(0,0,0);
 assert(weighted==31406589);
 std::cout<<"support orbits "<<reps<<" profiles checked "<<profiles<<" covering "<<weighted<<" nodes "<<nr<<'\n';
 for(int n=0;n<=18;n++)if(bylen[n])std::cout<<n<<' '<<bylen[n]<<'\n';
}
