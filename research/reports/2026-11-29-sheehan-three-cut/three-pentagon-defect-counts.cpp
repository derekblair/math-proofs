#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using A15=array<int,15>;
using A5=array<int,5>;
int redmask[15];
long long words=0,norainbow=0,canonical=0,bluegraphs=0,hard=0,fail=0,sum_even=0;
int min_witness=1000000; long long all_odd_fixed=0, all_unique_fixed=0;
struct BC{A5 p;array<array<int,15>,5> M{};array<bool,32> good{};};
bool canon(A15 const&C){
 for(int dir : {1,-1})for(int s=0;s<15;s++){
  array<int,3> rename{-1,-1,-1};int j=0;
  for(int i=0;i<15;i++){
   int x=C[(s+dir*i+15)%15];
   if(rename[x]<0)rename[x]=j++;
   if(rename[x]<C[i])return false;
   if(rename[x]>C[i])break;
  }
 }
 return true;
}
int parity(int const* g, int u, int v){
 auto go=[&](auto&& self, int w,int rem)->int{
  if(!rem)return (g[w]>>u)&1;
  int ans=0;
  for(int s=g[w]&rem;s;s&=s-1){
   int bit=s&-s; ans+=self(self,countr_zero(unsigned(bit)),rem^bit);
  }
  return ans;
 };
 return go(go,v,32767^(1<<u)^(1<<v));
}
int main(){
 for(int i=0;i<15;i++)redmask[i]=(1<<((i+14)%15))|(1<<((i+1)%15));
 A15 C{};for(int i=0;i<15;i++)C[i]=i/5;
 do{
  ++words;
  bool rainbow=false;
  for(int i=0;i<15;i++)if(C[i]!=C[(i+1)%15]&&C[i]!=C[(i+2)%15]&&C[(i+1)%15]!=C[(i+2)%15]){rainbow=true;break;}
  if(rainbow)continue;
  ++norainbow;
  if(!canon(C))continue;
  ++canonical;
  array<A5,3> co;
  int ks[3]{},at[15];
  for(int i=0;i<15;i++){at[i]=ks[C[i]];co[C[i]][ks[C[i]]++]=i;}
  vector<array<int,3>> even;
  bool forced=false;
  for(int i=0;i<15;i++){
   array<int,3> b{};
   for(int d=1;d<15;d++){
    int j=(i+d-1)%15; b[C[j]]|=1<<at[j];
    if(!(d&1)&&!(popcount(unsigned(b[0]))&1)&&!(popcount(unsigned(b[1]))&1)&&!(popcount(unsigned(b[2]))&1)){
     if(popcount(unsigned(b[0]))!=2&&popcount(unsigned(b[1]))!=2&&popcount(unsigned(b[2]))!=2)forced=true;
     even.push_back(b);
    }
   }
  }
  array<vector<BC>,3> opts;
  for(int c=0;c<3;c++){
   A5 P=co[c];
   do{
    if(P[1]>P[4])continue;
    bool ok=true;
    for(int i=0;i<5;i++)if((redmask[P[i]]>>P[(i+1)%5])&1){ok=false;break;}
    if(!ok)continue;
    BC z;z.p=P;
    z.good[0]=true;
    for(int i=0;i<5;i++){
     int a=P[i],b=P[(i+1)%5];
     z.good[(1<<at[a])|(1<<at[b])]=true;
     z.good[31^(1<<at[a])]=true;
     for(int j : {1,3}){
      int x=P[(i+j)%5],y=P[(i+j+1)%5];
      z.M[at[a]][x]|=1<<y;z.M[at[a]][y]|=1<<x;
     }
    }
    opts[c].push_back(z);
   }while(next_permutation(P.begin()+1,P.end()));
  }
  for(auto const& x:opts[0])for(auto const& y:opts[1])for(auto const& z:opts[2]){
   ++bluegraphs;
   if(forced)continue;
   bool hit=false;
   for(auto const& e:even)if(x.good[e[0]]&&y.good[e[1]]&&z.good[e[2]]){hit=true;break;}
   if(hit)continue;
   ++hard;
   int num=0;array<BC const*,3> B{&x,&y,&z};
   for(int u=0;u<15;u++){
    int v=(u+1)%15;
    if(C[u]==C[v])continue;
    int c=3-C[u]-C[v], g[15];
    auto& l=B[C[u]]->M[at[u]];auto& r=B[C[v]]->M[at[v]]; int fixed = 0, uniq = 0;
    for(int j=0;j<5;j++){
     auto& m=B[c]->M[j];
     for(int a=0;a<15;a++)g[a]=redmask[a]|l[a]|r[a]|m[a];
     int ct=parity(g,u,v); if(!(ct&1)){++num;++fixed;}if(ct==1)++uniq;
    }
    if(uniq==5 && ++all_unique_fixed==1){printf("fixed edge uniqueness obstruction %d,%d: ",u,v);for(auto b:B){for(int a:b->p)printf("%d,",a);printf(" ");}printf("\n");}
    if(!fixed && ++all_odd_fixed==1){printf("fixed edge obstruction %d,%d: ",u,v);for(auto b:B){for(int a:b->p)printf("%d,",a);printf(" ");}printf("\n");}
   }
   sum_even+=num;
   if(num<min_witness){
    min_witness=num;
    printf("record %d: ",num);for(int q:C)printf("%d",q);for(auto b:B){printf(" [");for(int v:b->p)printf("%d,",v);printf("]");}printf("\n");
   }
   if(!num)++fail;
  }
 }while(next_permutation(C.begin(),C.end()));
 printf("words %lld norainbow %lld canon %lld graphs %lld hard %lld fail %lld witnesses %lld min %d, fixed all odd %lld, fixed all unique %lld\n",words,norainbow,canonical,bluegraphs,hard,fail,sum_even,min_witness,all_odd_fixed,all_unique_fixed);
}
