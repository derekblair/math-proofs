#include <array>
#include <cassert>
#include <bit>
#include <cstdio>
#include <vector>
int main(){
 for(int r:{5,6,7})for(int m0:{10,11}){
  if(r!=6)continue;
  int n=1<<r;
  std::vector<int> S{0},tail;
  for(int a=0;a<r;a++)S.push_back(1<<a);
  for(int a=1;a<n;a++)if(std::popcount(unsigned(a))!=1)tail.push_back(a);
  std::array<unsigned,129> hist{};unsigned count=0,checks=0;
  auto go=[&](auto&& self,int idx)->void{
   if(int(S.size())==m0){
    for(unsigned m=0;m<(1u<<(m0-1-r));m++){
     std::array<int,128> V{};
     for(int i=0;i<m0;i++)V[S[i]]=i<=r||!(m>>(i-r-1)&1)?1:-1;
     for(int w=1;w<n;w*=2)for(int y=0;y<n;y++)if(!(y&w)){
      int a=V[y],b=V[y+w];V[y]=a+b;V[y+w]=a-b;
     }
     assert((V[0]&1)==(m0&1));
     if(count%1979==0){
      for(int y=0;y<n;y++){
       int v=0;
       for(int i=0;i<m0;i++){
        int a=i<=r||!(m>>(i-r-1)&1)?1:-1;
        if(std::popcount(unsigned(y&S[i]))&1)a=-a;
        v+=a;
       }
       assert(v==V[y]);
      }
      checks++;
     }
     unsigned weight=0;for(int y=0;y<n;y++)weight+=(V[y]%3)!=0;
     hist[weight]++;count++;
     if((m0==10&&weight<=31)||(m0==11&&weight<=32)){
      unsigned long long sm=0,nm=0,wm=0;
      for(int i=0;i<m0;i++){sm|=1ull<<S[i];if(i>r&&(m>>(i-r-1)&1))nm|=1ull<<S[i];}
      for(int y=0;y<n;y++)if(V[y]%3)wm|=1ull<<y;
      printf("%d %u %016llx %016llx %016llx\n", m0,weight,sm,nm,wm);
     }
    }
    return;
   }
   for(;idx<=int(tail.size())-(m0-int(S.size()));idx++){S.push_back(tail[idx]);self(self,idx+1);S.pop_back();}
  };
  go(go,0);
  unsigned expected=1;
  for(int i=1;i<=m0-r-1;i++)expected=expected*(int(tail.size())+1-i)/i;
  expected<<=m0-r-1;
  assert(count==expected);
  printf("r%d m%d rows %u scalar spotchecks %u\n",r,m0,count,checks);
  for(int y=0;y<=n;y++)if(hist[y])printf("%d:%u ",y,hist[y]);
  puts("");
 }
}
