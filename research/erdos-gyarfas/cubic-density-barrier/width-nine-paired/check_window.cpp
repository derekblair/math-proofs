#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <ranges>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
void need(bool p){if(!p)throw runtime_error("invalid window certificate");}
template<class T>T rd(istream& f){T x;need(bool(f>>x));return x;}
struct Row{vector<int> c; vector<U> out; int rank;};
bool arc(const Row& R,int a,int b){return (R.out[a]>>b)&1;}
bool adj(const Row& R,int a,int b){return arc(R,a,b)||arc(R,b,a);}
void literal(const Row& R,const vector<int>& cy,int target){
  int n=R.c.size();
  auto mid=[&](int x,int y){need(adj(R,x,y));return n+n*min(x,y)+max(x,y);};
  vector<pair<int,int>> ends(n+n*n+n,{-1,-1});
  vector<int> head(ends.size(),-1);
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(arc(R,x,y)){
    int z=mid(x,y);ends[z]={x,y};head[z]=y;
  }
  for(int x=0;x<n;x++){
    int cnt=0;for(int y=0;y<n;y++)cnt+=arc(R,y,x);
    need(cnt<=2);
    if(cnt==1){int z=n+n*n+x;ends[z]={-1,x};head[z]=x;}
  }
  auto Ed=[&](int x,int y){
    if(x==y)return false;
    if(y<n)swap(x,y);
    if(x<n)return ends[y].first==x||ends[y].second==x;
    return head[x]>=0&&head[x]==head[y];
  };
  int t=cy.size(), omit=max(0,2*t-target), add=max(0,target-2*t);
  vector<int> a;
  for(int i=0;i<t;i++){
    int l=cy[(i+t-1)%t],h=cy[i],r=cy[(i+1)%t];
    a.push_back(mid(l,h));
    bool inL=arc(R,l,h),inR=arc(R,r,h);
    if(omit&&inL&&inR){omit--;continue;}
    int det=-1;
    if(add&&(inL!=inR)){
      int tail=inL?l:r;
      for(int u=0;u<n;u++)if(u!=tail&&arc(R,u,h))det=mid(u,h);
      if(det<0)det=n+n*n+h;
      add--;
    }
    if(det>=0&&inL)a.push_back(det);
    a.push_back(h);
    if(det>=0&&inR)a.push_back(det);
  }
  need(!omit&&!add&&(int)a.size()==target);
  auto sorted=a;sort(sorted.begin(),sorted.end());
  need(adjacent_find(sorted.begin(),sorted.end())==sorted.end());
  for(int i=0;i<target;i++)need(Ed(a[i],a[(i+1)%target]));
}
int valid_target(const Row& R,const vector<int>& cy){
  int t=cy.size(), p=0;
  for(int i=0;i<t;i++){
    int l=cy[(i+t-1)%t],h=cy[i],r=cy[(i+1)%t];
    need(adj(R,l,h)&&adj(R,h,r));
    p+=arc(R,l,h)&&arc(R,r,h);
  }
  for(int y:{8,16})if(2*t-p<=y&&y<=3*t-2*p)return y;
  return 0;
}
int main(int argc,char** argv){
 try{
  need(argc==4||argc==5);int w=atoi(argv[1]),expected=atoi(argv[2]);
  ifstream in(argv[3]);need(in.good());int sz=rd<int>(in);need(sz>0&&sz<4'000'000);
  vector<Row>T(sz);map<vector<int>,int> roots;
  for(int id=0;id<sz;id++){
    auto &R=T[id];int n=rd<int>(in);R.rank=rd<int>(in);
    need(n>0&&n<62&&0<=R.rank&&R.rank<=expected);
    for(int i=0;i<n;i++)R.c.push_back(rd<int>(in));
    need(accumulate(R.c.begin(),R.c.end(),0)==w);
    need(ranges::all_of(R.c,[&](int x){return x>=0&&x<=w;}));
    vector<U> A;
    for(int i=0;i<n;i++){U x=rd<U>(in);need(!(x>>n)&&!(x>>i&1));A.push_back(x);}
    for(int i=0;i<n;i++){U x=rd<U>(in);need(!(x&~A[i]));R.out.push_back(x);}
    bool empty=true;
    for(int j=0;j<n;j++){
      int cnt=0;
      for(int i=0;i<n;i++){
        need((A[i]>>j&1)==(A[j]>>i&1));
        need((A[i]>>j&1)==(unsigned(arc(R,i,j))+unsigned(arc(R,j,i))));
        cnt+=arc(R,i,j);
      }
      need(cnt<=2);empty&=A[j]==0;
    }
    if(empty&&ranges::all_of(R.c,[](int v){return v>0;})){
      auto c=R.c;sort(c.begin(),c.end());need(roots.emplace(c,R.rank).second);
    }
  }
  vector<int> ns;
  auto partitions=[&](auto&& self,int n,int lo)->void{
    if(!n){need(roots.contains(ns));return;}
    for(int k=lo;k<=n;k++){ns.push_back(k);self(self,n-k,k);ns.pop_back();}
  };
  partitions(partitions,w,1);
  uint64_t gain[2]={0,0},moves=0;
  for(int id=0;id<sz;id++){
    const auto &R=T[id];int n=R.c.size(), total=rd<int>(in), got=0, rank=0;
    for(int a=0;a<n;a++)if(R.c[a])for(int b=a+1;b<n;b++)if(R.c[b]){
      need(rd<int>(in)==a&&rd<int>(in)==b);++got;
      int d=rd<int>(in);
      Row V=R;V.c[a]--;V.c[b]--;V.c.push_back(2);
      V.out[a]|=1ull<<n;V.out[b]|=1ull<<n;V.out.push_back(0);
      if(d==-1){
        int m=rd<int>(in);need(2<=m&&m<=9);
        vector<int>S={n};U seen=1ull<<n;
        for(int i=0;i<m;i++){
          int j=rd<int>(in);need(j>=0&&j<n&&!(seen>>j&1));seen|=1ull<<j;S.push_back(j);
        }
        need(S[1]==a&&S.back()==b);
        int k=valid_target(V,S);need(k);literal(V,S,k);gain[k==16]++;
      }else{
        need(d>=0&&d<sz);const Row &S=T[d];
        need(S.rank<R.rank);rank=max(rank,1+S.rank);
        int m=S.c.size();U seen=0;vector<int>x;
        for(int j=0;j<m;j++){
          int y=rd<int>(in);need(0<=y&&y<=n&&!(seen>>y&1));seen|=1ull<<y;
          x.push_back(y);need(S.c[j]==V.c[y]);
        }
        for(int i=0;i<=n;i++)if(V.c[i])need(seen>>i&1);
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(arc(S,i,j))need(arc(V,x[i],x[j]));
        moves++;
      }
    }
    need(got==total&&rank==R.rank);
  }
  string spare;need(!(in>>spare));
  cout<<"w="<<w<<" states="<<sz<<" roots="<<roots.size()<<" embeds="<<moves
      <<" literal_C8="<<gain[0]<<" literal_C16="<<gain[1]<<" upper="<<expected<<endl;
 }catch(const exception&e){cerr<<e.what()<<endl;return 1;}
}
