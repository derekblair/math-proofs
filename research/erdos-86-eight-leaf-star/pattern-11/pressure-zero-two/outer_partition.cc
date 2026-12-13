#include <algorithm>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using I=__uint128_t;
int pop(I a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int dst(int a,int b){return popcount(unsigned(a^b));}
I once(int i){return I(1)<<i;}
int pick(I a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
struct Hasher {uint64_t operator()(I x)const {return (uint64_t(x)*0x9e3779b97f4a7c15ULL)^(uint64_t(x>>64)*0xc2b2ae3d27d4eb4fULL);}};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int i,j,goal,n;
 while(cin>>i>>j>>goal>>n){
  vector<int>W(n),R;for(int& x:W)cin>>x;
  for(int x=0;x<256;x++)if(popcount(unsigned(x))>=4&&!(popcount(unsigned(x))&1)
     &&all_of(W.begin(),W.end(),[&](int y){return dst(x,y)>=4;}))R.push_back(x);
  int np;cin>>np;
  int pos[256];fill(pos,pos+256,-1);
  for(int k=0;k<int(R.size());k++)pos[R[k]]=k;
  vector<vector<I>> maps(np,vector<I>(R.size()));
  for(int p=0;p<np;p++){
    int v[8];for(int& x:v)cin>>x;
    for(int a=0;a<int(R.size());a++){
      int x=0;for(int b=0;b<8;b++)if(R[a]&(1<<b))x|=1<<v[b];
      if(pos[x]<0)return 2;
      maps[p][a]=once(pos[x]);
    }
  }
  vector<I> links(R.size()),balls(R.size());
  int idx[256]={},m=0;
  for(int x=0;x<256;x++)if(popcount(unsigned(x))&1)idx[x]=m++;
  for(int b=0;b<int(R.size());b++){
    for(int d=0;d<8;d++)balls[b]|=once(idx[R[b]^(1<<d)]);
    for(int c=0;c<int(R.size());c++)if(dst(R[b],R[c])==2)links[b]|=once(c);
  }
  auto press=[&](I X){
   I q=0;int k=0;
   for(;X;X&=X-1){q^=balls[pick(X)];k++;}
   return 4*k-pop(q)/2;
  };
  auto adj=[&](I X){
   I q=0;for(;X;X&=X-1)q|=links[pick(X)];
   return q;
  };
  vector<I>comps[9];
  unordered_set<I,Hasher> front;
  I all=0;
  for(int b=0;b<int(R.size());b++){front.insert(once(b));all|=once(b);}
  while(!front.empty()){
   unordered_set<I,Hasher> next;
   for(I X:front){
    if(pop(X)>=2)comps[press(X)].push_back(X);
    I y=adj(X)&~X;
    for(;y;y&=y-1){I z=X|once(pick(y));if(next.find(z)==next.end()&&press(z)<=goal)next.insert(z);}
   }
   front=move(next);
  }
  if (i!=0 || j!=0 || goal!=8) return 3;
  const vector<vector<int>> partitions={{8},{6,2},{4,4},{4,2,2},{2,2,2,2}};
  for(auto part:partitions){
    uint64_t ncores=0;unordered_set<I,Hasher> reps;
    auto norm=[&](I a){
     I low=a;
     for(auto &map:maps){I z=0;for(I b=a;b;b&=b-1)z|=map[pick(b)];low=min(low,z);}
     return low;
    };
    function<void(I,int,I)> en=[&](I open,int k,I acc){
     if(!k){reps.insert(norm(acc));return;}
     while(pop(open)>=k){int b=pick(open);open^=once(b);en(open&~links[b],k-1,acc|once(b));}
    };
    function<void(size_t,int,I,I)> mix=[&](size_t q,int start,I open,I core){
     if(q==part.size()){int k=13-n-pop(core);if(k>=0&&pop(open)>=k){ncores++;en(open,k,core);}return;}
     int p=part[q];
     for(int a=start;a<int(comps[p].size());a++){
      I Y=comps[p][a];
      if((open&Y)!=Y||pop(Y|core)>13-n)continue;
      if(q==0&&Y!=norm(Y))continue;
      mix(q+1,q!=0&&q+1<part.size()&&part[q+1]==p?a+1:0,open&~(Y|adj(Y)),core|Y);
     }
    };
    mix(0,0,all,0);
    vector<I> ordered(reps.begin(),reps.end());sort(ordered.begin(),ordered.end());
    string name="p0";for(int p:part)name+="-"+to_string(p);
    ofstream out(name+".txt");if(!out)return 2;
    uint64_t oriented=0;
    for(I Z:ordered){
     int stab=0;
     for(auto &map:maps){I y=0;for(I b=Z;b;b&=b-1)y|=map[pick(b)];stab+=y==Z;}
     if(stab<=0||np%stab)return 2;
     oriented+=np/stab;
     vector<int>x=W;for(;Z;Z&=Z-1)x.push_back(R[pick(Z)]);sort(x.begin(),x.end());
     for(int v:x)out<<v<<' ';out<<'\n';
    }
    cout<<name<<" "<<reps.size()<<" "<<oriented<<" "<<ncores<<" comps";
    for(int p=2;p<=goal;p+=2)cout<<" "<<comps[p].size();
    cout<<endl;
  }
 }
}
