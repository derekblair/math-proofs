#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <tuple>
using namespace std;
using Word=std::string;
using Pos=array<int,3>;
int nml(int x,int shift,const Pos& p,int sign=1) {
 int z[3]{x%3,x/3%3,x/9},r=0,f=1;
 for(int j=0;j<3;++j){r+=f*((3+sign*z[p[j]]+shift%3)%3);shift/=3;f*=3;}
 return r;
}
struct Gauge {
 vector<tuple<Pos,int,int>> arg;
 Word a;
};
int main(){
 map<int,Word> atl;
 for(int n=7;n<=10;++n){ifstream f("atlas/ATLAS"+to_string(n)+".bin",ios::binary);assert(f);Word data((istreambuf_iterator<char>(f)),{});assert(data.size()%n==0);atl[n]=move(data);}
 map<pair<int,int>,Gauge> gauges;
 struct Pick{bool known=false;string path;unsigned i=0,j=0;};
 map<pair<int,int>,map<pair<Word,Word>,Pick>> repr;
 map<pair<int,int>,long long> count;
 string w,path;
 int done;
 while(cin>>w>>path>>done){
  int a=stoi(w.substr(0,w.find('x'))),b=stoi(w.substr(w.find('x')+1));auto W=pair(a,b);
  ifstream f(path);assert(f);string header;getline(f,header);assert(header.starts_with("key "));
  unsigned i,j;
  while(f>>i>>j){
   assert(a*i+a<=atl[a].size()&&b*(j/27)+b<=atl[b].size());if(done<2)++count[W];
   auto z=pair(a,i);
   if(!gauges.contains(z)){
    auto& g=gauges[z];g.a.assign(a,127);
    Pos p{0,1,2};
    do{for(int sign:{1,-1})for(int k=0;k<27;++k){
     Word v=atl[a].substr(a*i,a);
     for(char& c:v)c=nml(c,k,p,sign);
     sort(v.begin(),v.end());
     if(v<g.a){g.a=v;g.arg.clear();}
     if(v==g.a)g.arg.emplace_back(p,k,sign);
    }}while(next_permutation(p.begin(),p.end()));
   }
   const auto& g=gauges.at(z);
   Word t(b,127);
   for(const auto& [p,k,sign]:g.arg){
    Word v=atl[b].substr(b*(j/27),b);
    for(char& c:v)c=nml(nml(c,j%27,Pos{0,1,2}),k,p,sign);
    sort(v.begin(),v.end()); t=min(t,v);
   }
   auto [it,fresh]=repr[W].try_emplace({g.a,t},Pick{bool(done),path,i,j});
   if(done==2)assert(!fresh);
   if(done)it->second.known=true;
  }
 }
 for(const auto& [w,n]:count){
  const string W=to_string(w.first)+"x"+to_string(w.second);
  long long need=0;for(const auto& [k,z]:repr[w])if(!z.known){cout<<W<<" "<<z.path<<" "<<z.i<<" "<<z.j<<"\n";++need;}
  cerr<<W<<" raw "<<n<<" representatives "<<repr[w].size()<<" new "<<need<<"\n";
 }
}
