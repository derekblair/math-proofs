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
int main(){
 string l;
 while(getline(cin,l))if(l.starts_with("FC ")){
  size_t off=3;
  auto read=[&](){size_t n;int i=stoi(l.substr(off),&n);off+=n;return i;};
  int c=read();G J{};for(int i=0;i<9;i++)J[i]=read();
  for(int missing=0;missing<=1;missing++){
   if(c+10-missing<28)continue;
   unsigned a[5]{};
   auto cover=[&](unsigned M){unsigned R=511 ^ M;for(unsigned q=R;q;q&=q-1)if(J[lo(q)]&R)return false;return true;};
   auto go=[&](auto&&self,G B,int k)->bool{
    if(k==5)return true;
    for(unsigned z=0;z<512;z++){
     unsigned N=z;bool ok=true;
     for(int i=0;i<k;i++)if(!(missing&&i==0&&k==1)){
      if(!cover(a[i]|z)){ok=false;break;}N|=1u<<(9+i);
     }
     if(!ok||pc(N)>8)continue;
     for(unsigned q=N;q;q&=q-1)if(pc(B[lo(q)])>=8){ok=false;break;}
     if(!ok)continue;
     G A=add(B,9+k,N);if(closes8(A,9+k))continue;
     a[k]=z;if(self(self,A,k+1))return true;
    }
    return false;
   };
   cout<<c<<" "<<10-missing<<" "<<go(go,J,0)<<endl;
  }
 }
}
