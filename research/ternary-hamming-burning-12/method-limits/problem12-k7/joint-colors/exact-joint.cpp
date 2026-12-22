#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
constexpr int N=22, D=23;
using I=std::int64_t;
using T=std::array<int,3>;
using V=std::array<I,D*D>;
using S=std::vector<std::pair<int,I>>;
std::array<std::vector<T>,D> charts;
std::array<std::array<I,D>,D> choose;
std::map<int,std::vector<S>> banks;
std::vector<int> blocks;
I maxima[15], mass, leaves=0;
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
I sum(){return std::accumulate(maxima+4,maxima+15,I(0));}
bool dothat(S const &s){
    I H[17]={};++leaves;
    for(auto [j,v]:s){int a=j/D,b=j%D,c=N-a-b;assert(c>=0);
      int k=std::max({1,8-a,8-b,8-c,a-7,b-7,c-7});
      assert(k<=15);H[k]+=v;
    }
    I p=H[15];
    for(int i=14;i>=4;--i){maxima[i]=std::max(maxima[i],p);p+=H[i];}
    return sum()>=mass;
}
bool run(unsigned i,int first,S const &s){
  if(i==blocks.size())return dothat(s);
  auto const &B=banks.at(blocks[i]);
  for(int j=first;j<(int)B.size();++j){
    int k=i+1<blocks.size()&&blocks[i+1]==blocks[i]?j:0;
    if(run(i+1,k,multiply(s,B[j])))return true;
  }
  return false;
}
int main(int argc,char **argv) {
  assert(argc>=2);
  for(int i=0;i<=N;i++){
    choose[i][0]=choose[i][i]=1;
    for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    for(int a=0;a<=i;a++)for(int b=0;a+b<=i;b++)charts[i].push_back({a,b,i-a-b});
  }
  mass=1;
  for(int k=1;k<argc;++k){int n=std::stoi(argv[k]);assert(n>0&&n<=22);blocks.push_back(n);mass*=multi(balanced(n));if(!banks.count(n))banks[n]=fresh(n);}
  assert(std::accumulate(blocks.begin(),blocks.end(),0)==N);
  std::sort(blocks.begin(),blocks.end(),[](int a,int b){return std::pair{banks[a].size(),a}<std::pair{banks[b].size(),b};});
  for(auto [n,b]:banks)std::cout<<"bank "<<n<<' '<<b.size()<<'\n';
  auto failure=run(0,0,S{{0,1}});
  std::cout<<(failure?"uncertifiable in this model":"passes")<<" leaves "<<leaves<<" mass "<<mass<<" combined bound "<<sum()<<'\n';
  for(int i=4;i<=14;i++)std::cout<<i<<' '<<maxima[i]<<'\n';
}

