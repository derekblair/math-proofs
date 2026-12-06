#include <algorithm>
#include <vector>
#include <map>
#include <unordered_map>
#include <string>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <cassert>
using namespace std;
using I=uint32_t;using E=uint64_t;
const I FULL=(1<<27)-1;
I blockmask[81];
vector<I> tri[27];
vector<E> bucket[512];vector<int> index81[54];int prefix[9];
unordered_map<I,bool> triCache;
vector<E>W;
uint64_t tested=0;
bool tile(I S){
 if(!S)return true;
 int p=__builtin_ctz(S);
 for(I t:tri[p])if((S&t)==t && tile(S^t))return true;
 return false;
}
void build(int d,int sz,int cols,int roles,I used){
 if(sz==6){
  I rest=FULL^used;
  auto j=triCache.find(rest);bool ok;
  if(j==triCache.end()){ok=tile(rest);triCache[rest]=ok;}else ok=j->second;
  if(!ok)return;
  int omit=511^roles;E key=0;
  for(int i=0;i<6;i++){
   int k=prefix[i],r=k/9-__builtin_popcount((unsigned)(omit&((1<<(k/9))-1)));
   key|=E(1)<<(9*r+k%9);
  }
  bucket[omit].push_back(key);return;
 }
 if(9-d<6-sz)return;
 if(9-d>6-sz)build(d+1,sz,cols,roles,used);
 for(int e=0;e<9;e++){
  if(cols>>e&1)continue;
  int i=9*d+e;I z=blockmask[i];
  if(z&used)continue;
  prefix[sz]=i;
  build(d+1,sz+1,cols|(1<<e),roles|(1<<d),used|z);
 }
}
bool cover(E U,const vector<E>& R){
 ++tested;
 if(!U)return true;
 vector<int> yes;size_t best=SIZE_MAX;
 for(E b=U;b;b&=b-1){
  int i=__builtin_ctzll(b);vector<int> V;
  for(int j:index81[i])if((R[j]&U)==R[j]){
   V.push_back(j);if(V.size()>=best)break;
  }
  if(V.empty())return false;
  if(V.size()<best){best=V.size();yes=move(V);}
  if(best<=1)break;
 }
 for(int j:yes){W.push_back(R[j]);if(cover(U^R[j],R))return true;W.pop_back();}
 return false;
}
int main(){
 ifstream f("orb-reps.txt");
 int n;f>>n;uint64_t ps=0,tc=0,passed=0;
 for(int j=0;j<n;j++){
  string name;int id,orbit,ntri;f>>name>>id>>orbit>>ntri;
  for(int i=0;i<81;i++){int a,b,c;f>>a>>b>>c;blockmask[i]=(1<<a)|(1<<b)|(1<<c);}
  for(auto&X:tri)X.clear();
  for(int i=0;i<ntri;i++){
   int a,b,c;f>>a>>b>>c;
   I B=(1<<a)|(1<<b)|(1<<c);tri[a].push_back(B);tri[b].push_back(B);tri[c].push_back(B);
  }
  for(auto&v:bucket)v.clear();
  triCache.clear();
  build(0,0,0,0,0);
  int nrow=0,no=0,fails=0;
  tested=0;
  for(int m=0;m<512;m++)if(__builtin_popcount((unsigned)m)==3){
   auto &R=bucket[m];nrow+=R.size();
   if(R.size()<9){fails++;continue;}
   for(auto&v:index81)v.clear();
   for(int s=0;s<int(R.size());s++)for(E b=R[s];b;b&=b-1)index81[__builtin_ctzll(b)].push_back(s);
   W.clear();
   if(cover((E(1)<<54)-1,R)){
    no++;
    cout<<"SURVIVOR "<<name<<" "<<id<<" mask "<<m<<" rows "<<R.size();
    for(E b:W)cout<<" "<<b;
    cout<<endl;
   }
  }
  cout<<"rep "<<name<<' '<<id<<" rows "<<nrow<<" cache "<<triCache.size()
      <<" fewer-than-9 "<<fails<<" projected-cover "<<no<<" steps "<<tested<<endl;
  ps+=nrow;tc+=tested;passed+=no;
 }
 cout<<"TOTAL reps "<<n<<" projected crowds "<<ps<<" cover steps "<<tc<<" survivors "<<passed<<endl;
}
