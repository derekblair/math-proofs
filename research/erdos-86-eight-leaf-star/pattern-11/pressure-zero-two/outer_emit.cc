#include <algorithm>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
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
    for(;y;y&=y-1){I z=X|once(pick(y));if(press(z)<=goal)next.insert(z);}
   }
   front=move(next);
  }
  uint64_t total=0,ncores=0,reps=0;
  function<void(I,int,I)> en=[&](I mask,int k,I acc){
   if(!k){
    ++total;
    for(auto &map:maps){
      I y=0;for(I b=acc;b;b&=b-1)y|=map[pick(b)];
      if(y<acc)return;
    }
    ++reps;
    vector<int> z=W;
    for(I b=acc;b;b&=b-1)z.push_back(R[pick(b)]);
    sort(z.begin(),z.end());
    for(int x:z)cout<<x<<' ';
    cout<<'\n';
    return;
   }
   while(pop(mask)>=k){int b=pick(mask);mask^=once(b);en(mask&~links[b],k-1,acc|once(b));}
  };
  function<void(int,int,int,I,I)> mix=[&](int left,int cap,int start,I open,I core){
   if(left==0){int k=13-n-pop(core);if(k>=0&&pop(open)>=k){ncores++;en(open,k,core);}return;}
   for(int p=min(left,cap);p>=2;p-=2)
    for(int a=(p==cap?start:0);a<int(comps[p].size());a++){
     I W=comps[p][a];
     if((open&W)!=W||pop(W|core)>13-n)continue;
     mix(left-p,p,a+1,open&~(W|adj(W)),core|W);
    }
  };
  mix(goal,goal,0,all,0);
  cerr<<i<<" "<<j<<" "<<goal<<" "<<total<<" "<<reps<<" "<<ncores<<endl;
 }
}
