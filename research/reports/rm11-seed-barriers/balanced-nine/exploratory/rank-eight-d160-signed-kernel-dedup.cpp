#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Word=pair<int,int>;
constexpr int limit=4096;
int main(int argc,char**argv){
 assert(argc==2);int n=stoi(argv[1]);assert(10<=n&&n<=14);int d=n-8;
 set<vector<int>> seen;string line;size_t total=0,drop=0,heavy=0;
 while(getline(cin,line)){
  if(line.empty())continue;
  istringstream in(line);int t,k,c;
  in>>t>>k;vector<int>E(d),S(d);
  in>>E[0]>>E[1]>>S[0]>>S[1]>>c;assert(c==0);
  for(int j=2;j<d;j++)in>>E[j]>>S[j];
  int w;in>>w;assert(in);
  vector<Word> words{{0,0}};
  for(int j=0;j<d;j++){
   assert(E[j]>0&&E[j]<128&&(S[j]==1||S[j]==-1));
   int p=(E[j]<<1)|(1<<(8+j))|int(popcount(unsigned(E[j]))%2==0);
   for(size_t z=0,m=words.size();z<m;z++)words.emplace_back(words[z].first^p,words[z].second^(S[j]<0));
  }
  array<array<int,30>,14> init{};
  for(auto [q,b]:words)for(int x=0;x<n;x++)if(q>>x&1)++init[x][2*popcount(unsigned(q))+b];
  vector<int> idx(n);iota(idx.begin(),idx.end(),0);
  stable_sort(idx.begin(),idx.end(),[&](int a,int b){return init[a]<init[b];});
  vector<int> color(n);
  for(int i=1;i<n;i++)color[idx[i]]=color[idx[i-1]]+(init[idx[i]]!=init[idx[i-1]]);
  while(true){
   vector<vector<int>> features(n);
   for(int x=0;x<n;x++)features[x].push_back(color[x]);
   // Refine by counts of containing relation words for each previous-color composition and sign.
   map<vector<int>,vector<int>> masks;
   for(auto [q,b]:words){
    vector<int> key(1+n);key[0]=b;
    for(int x=0;x<n;x++)if(q>>x&1)++key[1+color[x]];
    masks[key].push_back(q);
   }
   for(const auto& [key,rs]:masks){
    array<int,14> f{};
    for(int q:rs)for(int x=0;x<n;x++)if(q>>x&1)++f[x];
    for(int x=0;x<n;x++)features[x].push_back(f[x]);
   }
   stable_sort(idx.begin(),idx.end(),[&](int a,int b){return features[a]<features[b];});
   vector<int> next(n);
   for(int i=1;i<n;i++)next[idx[i]]=next[idx[i-1]]+(features[idx[i]]!=features[idx[i-1]]);
   if(next==color)break;
   color.swap(next);
  }
  vector<pair<int,int>> blocks;int size=1;
  for(int a=0,b;a<n;a=b){
   for(b=a+1;b<n&&color[idx[b]]==color[idx[a]];b++);
   blocks.emplace_back(a,b);
   for(int j=2;j<=b-a&&size<=limit;j++)size*=j;
  }
  ++total;
  if(size>limit){++heavy;cout<<line<<'\n';continue;}
  vector<int> best;
  auto visit = [&](auto&& self,int i)->void{
   if(i==(int)blocks.size()){
    vector<int> key;key.reserve(words.size());
    for(auto [q,b]:words){
     int t=0;for(int x=0;x<n;x++)if(q>>idx[x]&1)t|=1<<x;
     key.push_back(2*t+b);
    }
    sort(key.begin(),key.end());
    if(best.empty()||key<best)best.swap(key);
    return;
   }
   auto [a,b]=blocks[i];sort(idx.begin()+a,idx.begin()+b);
   do{self(self,i+1);}while(next_permutation(idx.begin()+a,idx.begin()+b));
  };
  visit(visit,0);
  best.push_back(k);best.push_back(t);best.push_back(w);
  if(seen.insert(best).second)cout<<line<<'\n';else ++drop;
 }
 cerr<<"rows="<<total<<" exact-equivalent-dropped="<<drop<<" unreduced-large-color-blocks="<<heavy<<'\n';
}
