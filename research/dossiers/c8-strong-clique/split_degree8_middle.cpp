#include <array>
#include <iostream>
#include <string>
using namespace std;
using G=array<unsigned,16>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
G add(G B,int n,unsigned mask){B[n]=mask;for(unsigned q=mask;q;q&=q-1)B[lo(q)]|=1u<<n;return B;}
bool closes8(const G&B,int x){
 auto dfs=[&](auto&&self,int y,unsigned R,int d)->bool{
  if(d==7)return (B[y]>>x)&1;
  for(unsigned q=B[y]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),d+1))return true;
  return false;
 };
 return dfs(dfs,x,(1u<<x)-1,0);
}
int main(int argc,char**argv){
 const int first=atoi(argv[1]),second=atoi(argv[2]),floor=atoi(argv[3]),K=(1<<first)-1;
 string l;
 while(getline(cin,l))if(l.starts_with("FC ")){
  size_t off=3;
  auto read=[&](){size_t n;int i=stoi(l.substr(off),&n);off+=n;return i;};
  int c=read();G J{};for(int i=0;i<first;i++)J[i]=read();
  for(int missing=0;missing<=3;missing++){
   int order=second;
   if(second==3&&missing)continue;
   int loss=missing==0?0:missing==1?1:2;
   int C=order*(order-1)/2-loss;
   if(c+C<floor)continue;
   auto isMissing=[&](int i,int j){return (loss>0&&i==0&&j==1)||(loss==2&&(missing==2?(i==0&&j==2):(i==2&&j==3)));};
   unsigned a[5]{};
   auto cover=[&](unsigned M){unsigned R=K ^ M;for(unsigned q=R;q;q&=q-1)if(J[lo(q)]&R)return false;return true;};
   auto go=[&](auto&&self,G B,int k)->bool{
    if(k==second)return true;
    for(unsigned z=0;z<=unsigned(K);z++){
     unsigned N=z;bool ok=true;
     for(int i=0;i<k;i++)if(!isMissing(i,k)){
      if(!cover(a[i]|z)){ok=false;break;}N|=1u<<(first+i);
     }
     if(!ok||pc(N)>8)continue;
     for(unsigned q=N;q;q&=q-1)if(pc(B[lo(q)])>=8){ok=false;break;}
     if(!ok)continue;
     G A=add(B,first+k,N);if(closes8(A,first+k))continue;
     a[k]=z;if(self(self,A,k+1))return true;
    }
    return false;
   };
   cout<<c<<" "<<C<<" "<<go(go,J,0)<<endl;
  }
 }
}
