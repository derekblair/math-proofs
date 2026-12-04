#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
constexpr int N=34, D=35, K=11, LAST=2*K;
using I=std::int64_t;
using T=std::array<int,3>;
using V=std::array<I,D*D>;
using S=std::vector<std::pair<int,I>>;
std::array<std::vector<T>,D> charts;
std::array<std::array<I,D>,D> choose;
std::map<int,std::vector<S>> banks;
std::vector<int> blocks;
I maxima[LAST+1], mass, leaves=0;
I multi(T const &h){auto [a,b,c]=h;return choose[a+b+c][a]*choose[b+c][b];}
T balanced(int n){int b=n/3,r=n%3;return {b,b+int(r==2),b+int(r>0)};}
V dot(T const &z,T const &h){
    V f{};
    for(T const a:charts[z[0]]){
      if(a[0]>h[0]||a[1]>h[1]||a[2]>h[2])continue;
      for(T const b:charts[z[1]]){
        T c={h[0]-a[0]-b[0],h[1]-a[1]-b[1],h[2]-a[2]-b[2]};
        if(c[0]<0||c[1]<0||c[2]<0)continue;
        int x=a[0]+b[1]+c[2],y=a[1]+b[2]+c[0];
        f[D*x+y]+=multi(a)*multi(b)*multi(c);
      }
    }
    assert(std::accumulate(f.begin(),f.end(),I(0))==multi(h));
    return f;
}
std::vector<S> fresh(int n){
    auto h=balanced(n);
    std::set<V> out;
    for(T const &z:charts[n])out.insert(dot(z,h));
    std::vector<S> result;
    for(V const &p:out){
      S s;
      for(int i=0;i<D*D;i++)if(p[i])s.emplace_back(i,p[i]);
      result.push_back(std::move(s));
    }
    return result;
}
S multiply(S const&a,S const&b){
    V tmp{};
    for(auto [i,v]:a)for(auto [j,w]:b){assert(i+j<D*D);tmp[i+j]+=v*w;}
    S out;
    for(int k=0;k<D*D;k++)if(tmp[k])out.emplace_back(k,tmp[k]);
    return out;
}
I sum(){return std::accumulate(maxima+4,maxima+LAST+1,I(0));}
bool dothat(S const &s){
    I H[LAST+2]={};++leaves;
    for(auto [j,v]:s){int a=j/D,b=j%D,c=N-a-b;assert(c>=0);
      int k=std::max({1,K+1-a,K+1-b,K+1-c,a-K,b-K,c-K});
      assert(k<=LAST+1);H[k]+=v;
    }
    I p=H[LAST+1];
    for(int i=LAST;i>=4;--i){maxima[i]=std::max(maxima[i],p);p+=H[i];}
    return sum()>=mass;
}
bool lastProduct(S const &a,S const &b){
    static auto tier=[](){
       std::array<unsigned,D*D> t{};
       for(int j=0;j<D*D;j++){
         int x=j/D,y=j%D,z=N-x-y;
         if(z>=0)t[j]=std::max({1,K+1-x,K+1-y,K+1-z,x-K,y-K,z-K});
       }
       return t;
    }();
    I H[LAST+2]={};++leaves;
    for(auto [i,v]:a)for(auto [j,w]:b)H[tier[i+j]]+=v*w;
    I hit=H[LAST+1];
    for(int i=LAST;i>=4;--i){maxima[i]=std::max(maxima[i],hit);hit+=H[i];}
    return sum()>=mass;
}
bool run(unsigned i,int first,S const &s){
  if(i==blocks.size())return dothat(s);
  auto const &B=banks.at(blocks[i]);
  for(int j=first;j<(int)B.size();++j){
    int k=i+1<blocks.size()&&blocks[i+1]==blocks[i]?j:0;
    if(i+1==blocks.size()){if(lastProduct(s,B[j]))return true;}
    else if(run(i+1,k,multiply(s,B[j])))return true;
  }
  return false;
}
std::vector<S> grouped(bool special){
 int n=special?2:4;
 std::array<std::vector<std::array<S,3>>,3> by;
 for(int j=0;j<3;j++){
  for(auto const &H:charts[j==0?n:4]){
   std::array<S,3> A;
   for(int c=0;c<3;c++){
    T h{1,1,1};
    if(j==0&&special)h[c]=0;else h[c]=2;
    V d=dot(H,h);
    for(int i=0;i<D*D;i++)if(d[i])A[c].emplace_back(i,d[i]);
   }
   by[j].push_back(std::move(A));
  }
 }
 std::set<V> laws;
 for(auto const &X:by[0])for(auto const &Y:by[1])for(auto const &Z:by[2]){
  V tmp{};
  for(int p=0;p<3;p++){
   S B=multiply(Y[(p+2)%3],Z[(p+1)%3]);
   for(int e=0;e<3;e++){
    if(special?(e==p):(e!=p))continue;
    S A=multiply(X[e],B);
    for(auto [i,v]:A)tmp[i]+=v;
   }
  }
  laws.insert(tmp);
 }
 std::vector<S> out;
 for(auto const &a:laws){
  S x;
  for(int i=0;i<D*D;i++)if(a[i])x.emplace_back(i,a[i]);
  out.push_back(std::move(x));
 }
 return out;
}
int main(){
 for(int i=0;i<=N;i++){
  choose[i][0]=choose[i][i]=1;
  for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
  for(int j=0;j<=i;j++)for(int k=0;k<=i-j;k++)charts[i].push_back({j,k,i-j-k});
 }
 banks[10]=grouped(true);banks[12]=grouped(false);
 for(auto [n,b]:banks)std::cerr<<"bank "<<n<<' '<<b.size()<<'\n';
 for(int rank=4;rank<=22;rank++){
  std::cout<<rank;
  for(auto order:{std::array<int,3>{10,12,12},std::array<int,3>{12,10,12},std::array<int,3>{12,12,10}}){
   V b{};
   for(int i=0;i<=34;i++)for(int j=0;i+j<=34;j++){
    int k=34-i-j;
    b[i*D+j]= (std::min({i,j,k})<12-rank||std::max({i,j,k})>11+rank);
   }
   int rem=34;
   for(int g=2;g>=0;g--){
    const int n=order[g];rem-=n;
    V c{};
    for(int x=0;x<=rem;x++)for(int y=0;x+y<=rem;y++){
     const int off=x*D+y;
     for(auto const &q:banks[n]){
      I z=0;for(auto [s,w]:q)z+=w*b[off+s];
      c[off]=std::max(c[off],z);
     }
    }
    b=c;
   }
   std::cout<<' '<<b[0];
  }
  std::cout<<'\n';
 }
}
