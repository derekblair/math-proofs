#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using U=std::uint64_t;
int p[11][11],j,t[165],n; U m[165];
std::vector<int> opts[55];
int ans[18]; U done,pass; int hist[18];
bool cover4(int a,int b) {
   int allowed=2047^(t[ans[a]]|t[ans[b]]);
   int s=allowed;
   do {
      if(std::popcount(unsigned(s))==4){
         bool good=true;
         for(int x=0;x<n;++x)if(x!=a&&x!=b&&!(t[ans[x]]&s)){good=false; break;}
         if(good)return true;
      }
      s=(s-1)&allowed;
   }while(s);
   return false;
}
void leaf(){
   ++done;
   for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)if(!cover4(a,b)){++hist[a];return;}
   ++pass;
   if(pass==1){
     std::printf("PASS WITNESS");
     for(int x=0;x<n;++x)std::printf(" %d",t[ans[x]]);
     std::puts("");std::fflush(stdout);
   }
}
void go(U rest,int d){
   if(!rest){leaf();return;}
   int best=56, q[12];
   for(U z=rest; z;z&=z-1){
      auto e=std::countr_zero(z);
      int k=0,q2[12];
      for(int id:opts[e])if((m[id]&rest)==m[id]){q2[k++]=id;if(k>=best)break;}
      if(k<best){if(!k)return;best=k;std::memcpy(q,q2,k*sizeof(int));if(k==1)break;}
   }
   for(int i=0;i<best;++i){ans[d]=q[i];go(rest^m[q[i]],d+1);}
}
int main(int argc,char**argv){
 for(int a=0;a<11;++a)for(int b=a+1;b<11;++b)p[a][b]=p[b][a]=j++;
 int z=0;
 for(int a=0;a<11;++a)for(int b=a+1;b<11;++b)for(int c=b+1;c<11;++c){
    t[z]=(1<<a)|(1<<b)|(1<<c);
    m[z]=(1ull<<p[a][b])|(1ull<<p[a][c])|(1ull<<p[b][c]);
    for(U q=m[z];q;q&=q-1)opts[std::countr_zero(q)].push_back(z);
    z++;
 }
 int str=argc>1?argv[1][0]-'0':0;
 const std::vector<std::vector<std::vector<int>>> cases={
   {{0,1,2,3}},{{0,1,2,3,4,5,6}},{{0,1,2},{3,4,5,6}},
   {{0,1,2},{0,3,4,5}},{{0,1,2},{0,3,1,4}}
 };
 U rest=(1ull<<55)-1;
 n=str?16:17;
 for(auto const& cycle:cases[str])
   for(unsigned a=0;a<cycle.size();++a)rest^=1ull<<p[cycle[a]][cycle[(a+1)%cycle.size()]];
 go(rest,0);
 std::printf("stratum %d n %d exact covers %llu all-pair b4 %llu\n",str,n,(unsigned long long)done,(unsigned long long)pass);
 for(int i=0;i<n;++i)std::printf("%s%d ",i?"":"failure-first-revoked ",hist[i]);std::puts("");
}
