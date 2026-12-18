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
 assert(argc==2);int n=stoi(argv[1]);assert(10<=n&&n<=16);int d=n-8;
 struct Rep{vector<Word> words;vector<int> color;};
 map<vector<int>,vector<Rep>> seen;string line;size_t total=0,drop=0,heavy=0;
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
  array<array<int,34>,16> init{};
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
    array<int,16> f{};
    for(int q:rs)for(int x=0;x<n;x++)if(q>>x&1)++f[x];
    for(int x=0;x<n;x++)features[x].push_back(f[x]);
   }
   stable_sort(idx.begin(),idx.end(),[&](int a,int b){return features[a]<features[b];});
   vector<int> next(n);
   for(int i=1;i<n;i++)next[idx[i]]=next[idx[i-1]]+(features[idx[i]]!=features[idx[i-1]]);
   if(next==color)break;
   color.swap(next);
  }
  vector<int> invariant;
  for(int x:idx)invariant.push_back(color[x]);
  vector<int> profiles;
  for(auto [q,b]:words){
   // Base 17 fields are not packed: store each profile directly.
   vector<int> v(n+1);
   v[0]=b;
   for(int x=0;x<n;x++)if(q>>x&1)++v[1+color[x]];
   profiles.insert(profiles.end(),v.begin(),v.end());
  }
  vector<vector<int>> rows;
  for(size_t i=0;i<profiles.size();i+=n+1)rows.emplace_back(profiles.begin()+i,profiles.begin()+i+n+1);
  sort(rows.begin(),rows.end());
  for(auto&v:rows)invariant.insert(invariant.end(),v.begin(),v.end());
  invariant.push_back(t);invariant.push_back(k);invariant.push_back(w);

  ++total;bool found=false;
  for(const auto& rep:seen[invariant]){
   int nodes=0;
   array<int,16> a{},b{};
   for(int i=0;i<n;i++)a[i]=idx[i];
   stable_sort(a.begin(),a.begin()+n,[&](int x,int y){
    return count(color.begin(),color.end(),color[x])<count(color.begin(),color.end(),color[y]);
   });
   auto visit=[&](auto&& self,int i,int used,const vector<int>& U,const vector<int>& V)->bool{
    if(i==n)return true; // all projection bits and original word labels agree exactly
    if(++nodes>limit)return false;
    vector<int> left(words.size()),right(words.size());
    for(size_t j=0;j<words.size();j++)left[j]=2*U[j]+(words[j].first>>a[i]&1);
    auto ls=left;sort(ls.begin(),ls.end());
    for(int x=0;x<n;x++)if(!(used>>x&1)&&rep.color[x]==color[a[i]]){
     b[i]=x;
     for(size_t j=0;j<rep.words.size();j++)right[j]=2*V[j]+(rep.words[j].first>>x&1);
     auto rs=right;sort(rs.begin(),rs.end());
     if(ls==rs&&self(self,i+1,used|(1<<x),left,right))return true;
    }
    return false;
   };
   vector<int> U,V;
   for(auto [q,b]:words)U.push_back(2*popcount(unsigned(q))+b);
   for(auto [q,b]:rep.words)V.push_back(2*popcount(unsigned(q))+b);
   if(visit(visit,0,0,U,V)){found=true;break;}
   if(nodes>limit)++heavy;
  }
  if(found)++drop;
  else{seen[invariant].push_back({words,color});cout<<line<<'\n';}

 }
 cerr<<"rows="<<total<<" exact-equivalent-dropped="<<drop<<" unreduced-large-color-blocks="<<heavy<<'\n';
}
