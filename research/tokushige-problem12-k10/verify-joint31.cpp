#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <sstream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
constexpr int N=31, D=32, K=10, LAST=2*K;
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
    for(T const a:charts[h[0]]){
      if(a[0]>z[0]||a[1]>z[1]||a[2]>z[2])continue;
      for(T const b:charts[h[1]]){
        T c={z[0]-a[0]-b[0],z[1]-a[1]-b[1],z[2]-a[2]-b[2]};
        if(c[0]<0||c[1]<0||c[2]<0)continue;
        int x=a[0]+b[1]+c[2],y=a[2]+b[0]+c[1];
        f[D*x+y]+=multi(a)*multi(b)*multi(c);
      }
    }
    auto denominator=multi(z);
    for(I &v:f){
       auto numerator=__int128(v)*multi(h);
       assert(numerator%denominator==0);
       v=numerator/denominator;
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
int main(int argc,char **argv) {
  int begin=argc>1?std::stoi(argv[1]):0, step=argc>2?std::stoi(argv[2]):1;
  for(int i=0;i<=N;i++){
    choose[i][0]=choose[i][i]=1;
    for(int j=1;j<i;j++)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    for(int a=0;a<=i;a++)for(int b=0;a+b<=i;b++)charts[i].push_back({a,b,i-a-b});
  }
  std::ifstream f("K10-GOOD-SHAPES.tsv");std::string line;
  int row=0,checked=0;
  while(getline(f,line)){
    if(row++%step!=begin)continue;
    std::istringstream entry(line);
    std::string shape, mode, part;I M,U;
    entry>>shape>>mode>>M>>U;
    assert(mode=="joint");
    mass=1; leaves=0; blocks.clear();std::fill(maxima,maxima+LAST+1,0);
    std::istringstream p(shape);
    while(getline(p,part,',')){
      int n=std::stoi(part);assert(n>0&&n<=N);
      blocks.push_back(n);mass*=multi(balanced(n));if(!banks.count(n))banks[n]=fresh(n);
    }
    assert(mass==M&&blocks.size()<=9);
    assert(std::accumulate(blocks.begin(),blocks.end(),0)==N);
    std::sort(blocks.begin(),blocks.end(),[](int a,int b){return std::pair{banks[a].size(),a}<std::pair{banks[b].size(),b};});
    assert(!run(0,0,S{{0,1}}));
    assert(sum()==U&&U<M);
    ++checked;
    std::cout<<shape<<' '<<mass<<' '<<sum()<<'\n';
  }
  assert(row==2184);
  std::cout<<"Verified "<<checked<<" shapes\n";
}

