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
std::map<int,std::vector<bool>> representatives;
unsigned anchor;
I maxima[LAST+1], mass, threshold, leaves=0;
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
    int sign=n;n=std::abs(n);
    auto h=balanced(n);
    std::set<V> out;
    for(T const &z:charts[n]){
      T H=h;std::sort(H.begin(),H.end());
      V sum{};
      do {
        V f=dot(z,H);
        for(int a=0;a<(int)f.size();++a)sum[a]+=f[a];
      } while(sign<0 && std::next_permutation(H.begin(),H.end()));
      out.insert(sum);
    }
    std::vector<S> result;
    for(V const &p:out){
      S s;
      for(int i=0;i<D*D;i++)if(p[i])s.emplace_back(i,p[i]);
      result.push_back(std::move(s));
    }
    return result;
}

std::vector<bool> orbitRepresentatives(int n,std::vector<S> const& bank){
    std::map<S,int> idx;
    for(int j=0;j<(int)bank.size();j++)assert(idx.emplace(bank[j],j).second);
    std::vector<bool> result(bank.size(),true);
    for(int j=0;j<(int)bank.size();j++){
        T perm{0,1,2};
        do{
            S image;
            for(auto [key,weight]:bank[j]){
                T v{key/D,key%D,n-key/D-key%D};
                assert(v[2]>=0);
                image.emplace_back(D*v[perm[0]]+v[perm[1]],weight);
            }
            std::sort(image.begin(),image.end());
            auto k=idx.find(image);
            assert(k!=idx.end());
            if(k->second<j){result[j]=false;break;}
        }while(std::next_permutation(perm.begin(),perm.end()));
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
    return sum()>=threshold;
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
    return sum()>=threshold;
}
bool run(unsigned i,int first,S const &s){
  if(i==blocks.size())return dothat(s);
  auto const &B=banks.at(blocks[i]);
  for(int j=first;j<(int)B.size();++j){
    if(i==anchor && !representatives.at(blocks[i])[j])continue;
    int k=i+1<blocks.size()&&blocks[i+1]==blocks[i]?j:0;
    if(i+1==blocks.size()){if(lastProduct(s,B[j]))return true;}
    else if(run(i+1,k,multiply(s,B[j])))return true;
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
  int count=0, total=0;
  for(int k=1;k<argc;++k){int n=std::stoi(argv[k]);int a=std::abs(n);assert(a>0&&a<=N);total+=a;blocks.push_back(n);mass*=multi(balanced(a));if(n<0){assert(a%3==1);mass*=3;count++;}if(!banks.count(n))banks[n]=fresh(n);}
  assert(total==34 && count==1);
  threshold=mass;
  std::sort(blocks.begin(),blocks.end(),[](int a,int b){return std::pair{banks[a].size(),a}<std::pair{banks[b].size(),b};});
  
  anchor=0;
  while(anchor<blocks.size()&&banks.at(blocks[anchor]).size()==1)++anchor;
  if(anchor<blocks.size()) representatives[blocks[anchor]]=orbitRepresentatives(std::abs(blocks[anchor]),banks.at(blocks[anchor]));
  for(auto const& [n,b]:banks)std::cout<<"bank "<<n<<' '<<b.size()<<'\n';

  auto failure=run(0,0,S{{0,1}});
  std::cout<<(failure?"uncertifiable in this model":"passes")<<" leaves "<<leaves<<" mass "<<mass<<" threshold "<<threshold<<" combined bound "<<sum()<<'\n';
  for(int i=4;i<=LAST;i++)std::cout<<i<<' '<<maxima[i]<<'\n';
}

