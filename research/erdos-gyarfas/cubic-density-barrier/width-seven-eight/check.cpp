#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
void need(bool b){if(!b)throw runtime_error("malformed proof certificate");}
struct Row { vector<int> slots; vector<vector<int>> adj; int rank; };
template<class T> T rd(istream& f){T z;need(bool(f>>z));return z;}
vector<int> witness(int width, int depth, const vector<pair<int,int>>& choices){
  if((int)choices.size()!=depth)throw runtime_error("bad witness length");
  vector<int> c(width,1);
  vector<vector<int>> adj(width);
  auto dyad=[&](int z){
    auto walk=[&](auto&& walk,int a,U seen,int d)->bool{
      for(int b:adj[a]){
        if(b==z&&(d==3||d==7))return true;
        if(d<7&&!(seen>>b&1)&&walk(walk,b,seen|1ull<<b,d+1))return true;
      }
      return false;
    };
    return walk(walk,z,1ull<<z,0);
  };
  for(auto [a,b]:choices){
    int n=c.size();need(a>=0&&a<b&&b<n&&c[a]>0&&c[b]>0);
    c[a]--;c[b]--;c.push_back(2);adj[a].push_back(n);adj[b].push_back(n);adj.push_back({a,b});
    need(!dyad(n));
  }
  return c;
}
int main(int argc,char**argv){
 try{
  need(argc==4||argc==5);
  int width=atoi(argv[1]), expected=atoi(argv[2]);
  ifstream f(argv[3]);need(f.good());int n=rd<int>(f);need(n>0&&n<=1'000'000);
  vector<Row>T(n);
  map<vector<int>,int> empty;
  for(int idx=0;idx<n;idx++){
    auto& R=T[idx];int m=rd<int>(f);R.rank=rd<int>(f);
    need(m>0&&m<63&&R.rank>=0&&R.rank<=expected);
    for(int j=0;j<m;j++)R.slots.push_back(rd<int>(f));
    need(accumulate(R.slots.begin(),R.slots.end(),0)==width);
    need(all_of(R.slots.begin(),R.slots.end(),[&](auto x){return 0<=x&&x<=width;}));
    bool e=true;vector<U> masks;
    for(int j=0;j<m;j++){U bits=rd<U>(f);need(!(bits>>m)&&!(bits>>j&1));masks.push_back(bits);e&=!bits;}
    for(int j=0;j<m;j++){
      vector<int> B;
      for(int h=0;h<m;h++){need((masks[j]>>h&1)==(masks[h]>>j&1));if(masks[j]>>h&1)B.push_back(h);}
      R.adj.push_back(move(B));
    }
    if(e&&ranges::all_of(R.slots,[](auto a){return a>0;})){auto v=R.slots;sort(v.begin(),v.end());need(empty.emplace(v,idx).second);}
  }
  auto part=[&](auto&& self,int rem,int lo,vector<int> &p)->void{
    if(!rem){need(empty.contains(p));return;}
    for(int a=lo;a<=rem;a++){p.push_back(a);self(self,rem-a,a,p);p.pop_back();}
  };
  vector<int>p;part(part,width,1,p);
  long long usable=0,closed=0;
  for(int idx=0;idx<n;idx++){
    auto R=T[idx];int m=R.slots.size();
    int moves=rd<int>(f),got=0,rk=0;
    auto adj=R.adj;
    for(int a=0;a<m;a++)if(R.slots[a])for(int b=a+1;b<m;b++)if(R.slots[b]){
      adj[a].push_back(m);adj[b].push_back(m);adj.push_back({a,b});
      auto walk=[&](auto&& walk,int x,U seen,int d)->bool{
        for(int y:adj[x]){
          if(y==m&&(d==3||d==7))return true;
          if(d<7&&!(seen>>y&1)&&walk(walk,y,seen|1ull<<y,d+1))return true;
        }
        return false;
      };
      if(!walk(walk,m,1ull<<m,0)){
        need(got++<moves);usable++;
        need(rd<int>(f)==a&&rd<int>(f)==b);
        int next=rd<int>(f);need(next>=0&&next<n);
        const auto& Q=T[next];
        need(Q.rank<R.rank);rk=max(rk,1+Q.rank);
        vector<int> x(Q.slots.size());U in=0;
        auto c=[&](int z){return z==m?2:R.slots[z]-(z==a)-(z==b);};
        for(int i=0;i<(int)x.size();i++){
          int z=rd<int>(f);need(z>=0&&z<=m&&!(in>>z&1));
          x[i]=z;in|=1ull<<z;need(Q.slots[i]==c(z));
        }
        for(int z=0;z<=m;z++)if(c(z)>0)need(in>>z&1);
        for(int i=0;i<(int)x.size();i++)for(int j:Q.adj[i])
          need(find(adj[x[i]].begin(),adj[x[i]].end(),x[j])!=adj[x[i]].end());
      }else closed++;
      adj.pop_back();adj[a].pop_back();adj[b].pop_back();
    }
    need(got==moves&&rk==R.rank);
  }
  string spare;need(!(f>>spare));
  if(argc==5){
    ifstream g(argv[4]);vector<pair<int,int>>w;
    for(int i=0;i<expected;i++){int a=rd<int>(g),b=rd<int>(g);w.push_back({a,b});}
    need(!(g>>spare));witness(width,expected,w);
  }
  cout<<"width="<<width<<" states="<<n<<" roots="<<empty.size()
      <<" embedded="<<usable<<" closed="<<closed<<" upper="<<expected
      <<" literal_lower="<<(argc==5)<<endl;
 }catch(const exception&e){cerr<<e.what()<<endl;return 1;}
}
