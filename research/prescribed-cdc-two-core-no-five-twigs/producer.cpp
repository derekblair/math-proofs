#include <bits/stdc++.h>
using namespace std;using U=uint16_t;const U TOP=32768;
using L=vector<U>;using R=array<L,7>;using P=array<int,6>;
int edge[6][6];vector<pair<int,int>> pairs;
U good[15],net[32768],rep[32768];bool fastGood[32768];
vector<P> Pm;vector<array<int,15>> actions;
bool condition(int a,int b){
 P p{0,1,2,3,4,5};for(int h:{a,b}){
  auto [i,j]=pairs[h];int x=p[i],y=p[j];for(int &t:p)if(t==y)t=x;
 }
 bool joins=false;for(int h=1;h<6;h++)joins|=p[h]==p[0];
 return joins&&p[4]!=p[5];
}
U canonical(U f){return (f&TOP)||fastGood[f]?TOP:rep[net[f]];}
L best(L v){
 if(find(v.begin(),v.end(),TOP)!=v.end())return {TOP};
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 L r;for(int i=0;i<v.size();i++){
  bool keep=true;for(int j=0;j<v.size();j++)if(i!=j&&(net[v[i]]&~net[v[j]])==0){keep=false;break;}
  if(keep)r.push_back(v[i]);
 }
 return r;
}
L product(L const&a,L const&b,U w=0){
 if(a.empty()||b.empty())return {};
 L r;for(auto x:a)for(auto y:b){
  U z=canonical(x|y|w);if(z==TOP)return {TOP};r.push_back(z);
 }return best(r);
}
R fork(R const&a,R const&b){
 R r;
 for(int i=0;i<6;i++){
  r[i]=product(a[i],b[6]);auto z=product(b[i],a[6]);r[i].insert(r[i].end(),z.begin(),z.end());r[i]=best(r[i]);
 }
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){
  auto z=product(a[i],b[j],edge[i][j]);r[6].insert(r[6].end(),z.begin(),z.end());
 }
 r[6]=best(r[6]);return r;
}
int sup(R const&a){int s=0;for(int i=0;i<6;i++)if(!a[i].empty())s|=1<<i;return s;}
bool sO(R const&a){for(int i=0;i<6;i++)if(!a[i].empty()&&a[i][0]==TOP)return true;return false;}
bool sC(R const&a){return a[6][0]==TOP;}
struct X{R a;vector<R> O;int s;string w;vector<string> words;};
vector<X>N,O;set<R> sn,so;
void push(vector<X>&s,set<R>&known,R const&r,string const&witness){
 if(known.contains(r))return;
 map<R,string> out;
 for(int i=0;i<Pm.size();i++){
  auto &p=Pm[i];R z;
  for(int k=0;k<7;k++){
   L &w=z[k==6?6:p[k]];
   for(auto d:r[k]){
    if(d==TOP){w.push_back(d);continue;}
    U e=0;for(;d;d&=d-1)e|=1U<<actions[i][countr_zero(d)];w.push_back(canonical(e));
   }
   sort(w.begin(),w.end());
  }
  string w=witness;for(char &l:w)if('0'<=l&&l<='5')l='0'+p[l-'0'];
  out.try_emplace(z,move(w));
 }
 R f=out.begin()->first;X x{f,{},sup(f),out.begin()->second,{}};
 for(auto&[z,w]:out){known.insert(z);x.O.push_back(z);x.words.push_back(w);}
 s.push_back(move(x));
}
int main(int argc,char**argv){
 assert(argc==2);uint64_t bound=stoull(argv[1]),n=0;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  edge[i][j]=edge[j][i]=1U<<pairs.size();pairs.push_back({i,j});
 }
 int bits=0;for(int i=0;i<15;i++)for(int j=0;j<i;j++)if(condition(i,j)){good[i]|=1U<<j;good[j]|=1U<<i;bits++;}
 for(U x=1;x<32768;x++){
  int i=countr_zero(x);U y=x&(x-1);
  fastGood[x]=fastGood[y]||(good[i]&y);net[x]=net[y]|good[i];
 }
 fill(rep,rep+32768,TOP);int cls=0;
 for(U x=0;x<32768;x++)if(!fastGood[x]&&rep[net[x]]==TOP){rep[net[x]]=x;cls++;}
 cout<<"distinct failure-neighborhood states "<<cls<<endl;
 cout<<"useful physical plane pairs "<<bits<<endl;
 P p{};iota(p.begin(),p.end(),0);do{
  if(p[0]!=0||p[4]<4||p[5]<4)continue;
  Pm.push_back(p);array<int,15> a{};for(int i=0;i<15;i++){auto[x,y]=pairs[i];a[i]=countr_zero(unsigned(edge[p[x]][p[y]]));}
  actions.push_back(a);
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<6;i++){R a;a[i]=a[6]={0};push(N,sn,a,to_string(i));push(O,so,a,to_string(i));}
 for(int i=0;i<N.size();i++){
  if(i%100==0)cout<<"N "<<i<<"/"<<N.size()<<" O "<<O.size()<<" joins "<<n<<endl;
  R a=N[i].a;
  for(int j=0;j<=i;j++){
   auto bs=N[j].O;
   for(int jx=0;jx<bs.size();jx++){auto &b=bs[jx];
    if(n++==bound||N.size()>10000){cout<<"UNKNOWN resource N "<<N.size()<<" O "<<O.size()<<" probes "<<n<<endl;return 3;}
    R z=fork(a,b);
    if(!sO(z)){
     string q="("+N[i].w+","+N[j].words[jx]+")";push(O,so,z,q);if(!sC(z))push(N,sn,z,q);
    }
   }
  }
 }
 cout<<"CLOSURE N "<<N.size()<<"/"<<sn.size()<<" O "<<O.size()<<"/"<<so.size()<<" probes "<<n<<endl;
 uint64_t t=0;
 for(int i=0;i<O.size();i++)for(int j=0;j<=i;j++)for(int jx=0;jx<O[j].O.size();jx++){auto &b=O[j].O[jx];
  if((O[i].s|sup(b))!=63)continue;
  if(t++==bound){cout<<"UNKNOWN terminal "<<t<<endl;return 3;}
  R z=fork(O[i].a,b);if(!sC(z)){
   cout<<"FOUND failure full-six i/j "<<i<<"/"<<j<<" terminal "<<t<<endl;
   cout<<"literal witness ("<<O[i].w<<","<<O[j].words[jx]<<")"<<endl;return 42;
  }
 }
 cout<<"COMPLETE full-six always gives a good plane, "<<t<<" terminal probes"<<endl;
}
