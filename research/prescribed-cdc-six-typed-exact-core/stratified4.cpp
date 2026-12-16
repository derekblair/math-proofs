#define main old_colour_main
#include "colour4.cpp"
#undef main
#include <map>
#include <set>
#include <functional>
struct States {
 U f;int s;
 vector<pair<U,int>> capThree,capTwo;
 vector<U> proper;
};
U clipV(U x,int cap){
 U y=0;for(int i=0;i<7;i++){int u=x>>(5*i)&31;y|=U(5*min(cap,u/5)+min(cap,u%5))<<(5*i);}return y;
}
U make(U x,U y,int cap){
 U out=0;for(int i=0;i<7;i++){
  int u=x>>(5*i)&31,v=y>>(5*i)&31,a=u/5+v/5,b=u%5+v%5;
  out|=U(5*min({cap,a,b+1})+min({cap,b,a+1}))<<(5*i);
 }return out;
}
bool robust(U a,U b,U c=0){
 for(int i=0;i<7;i++){
  int u=a>>(5*i)&31,v=b>>(5*i)&31,w=c>>(5*i)&31;
  if(u/5+v/5+w/5<4||u%5+v%5+w%5<4)return false;
 }return true;
}
bool ge(U a,U b){
 for(int i=0;i<7;i++){
  int u=a>>(5*i)&31,v=b>>(5*i)&31;
  if(u/5<v/5||u%5<v%5)return false;
 }return true;
}
vector<tuple<U,U,int>> frontier(vector<tuple<U,U,int>> A){
 sort(A.begin(),A.end(),[](auto x,auto y){
  auto [f,c,h]=x;auto [g,d,k]=y;
  return tuple{popcount(f),f,h,~c}<tuple{popcount(g),g,k,~d};
 });
 vector<tuple<U,U,int>> B;
 for(auto [f,c,h]:A){
  bool skipped=false;
  for(auto [g,d,k]:B)if(k<=h&&!(g&~f)&&ge(d,c)){skipped=true;break;}
  if(!skipped)B.emplace_back(f,c,h);
 }
 return B;
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 init();
 vector<States> V;unordered_map<U,int> key;
 ifstream rows(argv[1]);U x,y,z;
 while(rows>>hex>>x>>y){key[x]=V.size();V.push_back({x,support(x),{},{},{}});}
 if(!rows.eof())return 2;
 vector<set<pair<int,int>>> join(V.size());
 ifstream r(argv[2]);
 while(r>>hex>>x>>y>>z)for(auto const&p:perms){
  int i=key.at(image(x,p)),j=key.at(image(y,p)),k=key.at(image(z,p));if(j<i)swap(i,j);join[k].insert({i,j});
 }
 if(!r.eof())return 2;
 ifstream caps(argv[3]);int n;
 while(caps>>hex>>x>>y>>dec>>n)if(V[key.at(x)].s!=15)V[key.at(x)].proper.push_back(y);
 if(!caps.eof())return 2;
 vector<int> order(V.size());iota(order.begin(),order.end(),0);
 sort(order.begin(),order.end(),[&](int i,int j){return pair{popcount(V[i].f),V[i].f}<pair{popcount(V[j].f),V[j].f};});
 vector<tuple<U,U,int>> R3,R2;array<int,4> hist{};
 uint64_t forms=0;
 for(int k:order){
  auto& out=V[k];if(out.s!=15)continue;
  set<pair<U,int>> A,B;
  vector<U> mono;
  auto project=[&](States const& a,int cap)->vector<pair<U,int>>{
   if(a.s==15)return cap==3?a.capThree:a.capTwo;
   set<pair<U,int>> t;for(U x:a.proper)t.insert({clipV(x,cap),0});
   return {t.begin(),t.end()};
  };
  for(auto [i,j]:join[k]){
   const auto&a=V[i];const auto&b=V[j];
   if(i==k||j==k){
    const auto&m=i==k?b:a;
    if(m.s==15||popcount(m.f)!=1||m.proper.size()!=1)return 4;
    mono.push_back(m.proper[0]);continue;
   }
   if(popcount(a.f)>=popcount(out.f)||popcount(b.f)>=popcount(out.f))return 5;
   if(!(a.s==15&&b.s==15))
    for(auto [c,h]:project(a,3))for(auto [d,t]:project(b,3)){
     if(h||t)return 6;
     A.insert({make(c,d,3),0});++forms;
    }
   for(auto [c,h]:project(a,2))for(auto [d,t]:project(b,2)){
    int e=max(h,t)+(a.s==15&&b.s==15);
    if(e<=3){B.insert({make(c,d,2),e});++forms;}
   }
  }
  sort(mono.begin(),mono.end());mono.erase(unique(mono.begin(),mono.end()),mono.end());
  if(mono.size()>1)return 7;
  if(!mono.empty()){
   for(int i=0;i<2;i++){
    auto c=A,d=B;
    for(auto [v,h]:c)A.insert({make(v,mono[0],3),h});
    for(auto [v,h]:d)B.insert({make(v,mono[0],2),h});
   }
  }
  out.capThree={A.begin(),A.end()};out.capTwo={B.begin(),B.end()};
  for(auto [c,h]:A)R3.emplace_back(out.f,c,h);
  for(auto [c,h]:B){R2.emplace_back(out.f,c,h);++hist[h];}
 }
 cout<<"literal typed cap recipes "<<forms<<" path3 "<<R3.size()<<" branch2 "<<R2.size()<<" by height";
 for(int n:hist)cout<<" "<<n;cout<<endl;
 auto A=frontier(R3),B=frontier(R2);
 cout<<"dominance path3 "<<A.size()<<" branch2 "<<B.size()<<endl;
 uint64_t pairs=0,triples=0;
 for(int i=0;i<A.size();i++)for(int j=0;j<=i;j++){
  auto [a,c,h]=A[i];auto [b,d,t]=A[j];
  ++pairs;if(!(a&b)&&robust(c,d))return 8;
 }
 cout<<"exact path3 terminal joins "<<pairs<<" noflow 0"<<endl;
 int minwidth=64;for(auto [a,c,h]:B)minwidth=min(minwidth,popcount(a));
 vector<U> LF;vector<Raw> RF;for(auto [f,c,h]:B){LF.push_back(image(f,L));RF.push_back(entry(f));}
 unordered_map<U,vector<int>> hostile;
 uint64_t alive=0;
 for(int i=0;i<B.size();i++)for(int j=0;j<=i;j++){
  auto [a,c,h]=B[i];auto [b,d,t]=B[j];
  ++triples;
  U w=::join(LF[i],RF[j]);
  if(64-popcount(w)<minwidth)continue;
  auto it=hostile.find(w);
  if(it==hostile.end()){
   vector<int> r;for(int k=0;k<B.size();k++)if(!(get<0>(B[k])&w))r.push_back(k);
   it=hostile.emplace(w,move(r)).first;
  }
  for(int k:it->second){++alive;if(robust(c,d,get<1>(B[k])))return 9;}
 }
 cout<<"exact branch2 terminal pair queries "<<triples<<" color-hostile triples "<<alive<<" noflow 0"<<endl;
}
