#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int first(unsigned x){return __builtin_ctz(x);}
long long count(int n,int Delta,int cap,int slackPlus,int only=-1) {
 const int b0=cap + 20 + slackPlus - (7-n)*Delta;
 if(b0<0){cout<<n<<' '<<Delta<<' '<<slackPlus<<" 0 0\n";return 0;}
 int B[7][7]{},dE=0;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)B[x][y]=B[y][x]=1<<dE++;
 vector<array<int,3>> W;
 vector<vector<unsigned>> bank(n+1);
 vector<int> p(n);iota(p.begin(),p.end(),0);
 do{for(int r=4;r<=n;r++){
  if(!is_sorted(p.begin()+r,p.end())||p[0]!=*min_element(p.begin(),p.begin()+r)||p[1]>=p[r-1])continue;
  unsigned mask=0;for(int j=0;j<r;j++)mask|=B[p[j]][p[(j+1)%r]];
  bank[r].push_back(mask);
 }}while(next_permutation(p.begin(),p.end()));
 long long tested=0,bad=0,smallBad=0;
 for(unsigned M=0;M<(1u<<dE);M++){
  if(only>=0 && bc(M)!=only)continue;
  int budget=b0-bc(M);if(budget<0)continue;
  array<int,7>d{},t{};
  array<unsigned,7>N{};
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
   if(M&B[x][y])d[x]++;
   else N[x]|=1u<<y;
  }
  W.clear();
  for(unsigned A=0;A<(1u<<n);A++)if(bc(A)==4){
   int best=100,req=4;
   for(int x=0;x<n;x++)if(A>>x&1)for(int y=x+1;y<n;y++)if(A>>y&1)
    if((((1u<<n)-1)&~A)&~(N[x]|N[y]))req=3;
   vector<pair<int,int>> E;
   for(int x=0;x<n;x++)if(A>>x&1)for(int y=x+1;y<n;y++)if((A&N[x])>>y&1)E.push_back({x,y});
   for(size_t i=0;i<E.size();i++)for(size_t j=i+1;j<E.size();j++)for(size_t k=j+1;k<E.size();k++){
    array<unsigned,7>T{};
    for(auto q:{i,j,k}){auto[x,y]=E[q];T[x]|=1<<y;T[y]|=1<<x;}
    for(unsigned roots=A;roots;roots&=roots-1){
     int root=first(roots),cost=d[root];unsigned O=1u<<root,front=O;
     while(front){int x=first(front);front&=front-1;
      unsigned z=T[x]&~O;O|=z;front|=z;
      for(;z;z&=z-1)cost+=max(0,d[first(z)]-d[x]);
     }
     if(O==A)best=min(cost,best);
    }
   }
   if(best<100)W.push_back({int(A),best,req});
  }
  array<vector<unsigned>,5> QP;
  for(int r=4;r<=n;r++){
   for(unsigned q:bank[r])if(bc(q&~M)==8-r)QP[8-r].push_back(q&~M);
   auto& Z=QP[8-r];sort(Z.begin(),Z.end());Z.erase(unique(Z.begin(),Z.end()),Z.end());
  }
  function<void(int,int)> go=[&](int u,int left){
   if(u<n-1){for(int i=0;i<=left;i++){t[u]=d[u]+i;go(u+1,left-i);}return;}
   t[u]=d[u]+left;tested++;
   for(auto [A,cost,need]:W){
    for(;A;A&=A-1){int x=first(A);cost+=t[x]-d[x];}
    if(cost<=Delta-6-need)return;
   }
   array<unsigned,5> good{};
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!(M&B[x][y])){
    int L=Delta-2-max(t[x],t[y]);for(int k=1;k<=min(4,L);k++)good[k]|=B[x][y];
   }
   for(int s=1;s<=4;s++)for(auto q:QP[s]){
    bool ok=true;for(int k=1;k<=s;k++)if(bc(q&good[k])<s+1-k){ok=false;break;}
    if(ok)return;
   }
   if(Delta==12 && slackPlus==0 && n==5){
    assert(budget==0 && bc(M)==6);
    array<int,7> z=d;sort(z.begin(),z.begin()+n);
    assert((z==array<int,7>{0,3,3,3,3,0,0}));
   }
   if(Delta==11 && slackPlus==0 && n==5 && bc(M)<=6){
    assert(bc(M)==6);++smallBad;
    array<int,7> z=d;sort(z.begin(),z.begin()+n);
    assert((z==array<int,7>{0,3,3,3,3,0,0}));
    int lights=0;
    for(int x=0;x<n;x++)if(d[x]==3 && t[x]==3)lights++;
    assert(lights>=2);
   }
   if(Delta==10 && slackPlus==0 && n==6){
    assert(budget==7 && bc(M)==6);
    array<int,7> z=d,w=t;sort(z.begin(),z.begin()+n);sort(w.begin(),w.begin()+n);
    assert((z==array<int,7>{0,0,3,3,3,3,0}));
    assert((w==array<int,7>{0,3,3,3,3,7,0}));
    for(int x=0;x<n;x++)if(d[x])assert(t[x]==3);
   }
   if(Delta==10 && n==5 && cap==10 && only==6){
    array<int,7> z=d;sort(z.begin(),z.begin()+n);
    assert((z==array<int,7>{0,3,3,3,3,0,0}));
   }
   if(Delta==10 && n==5 && cap==10 && only==7){
    array<int,7> z=d;sort(z.begin(),z.begin()+n);
    assert((z==array<int,7>{2,2,2,4,4,0,0}) || (z==array<int,7>{1,3,3,3,4,0,0}));
   }
   if(bad<5 && n<6 && only<0){cout<<"W "<<n<<' '<<Delta<<' '<<slackPlus<<' '<<M;for(int x=0;x<n;x++)cout<<' '<<t[x];cout<<'\n';}
   bad++;
  };
  go(0,budget);
 }
 cout<<n<<' '<<Delta<<' '<<slackPlus<<' '<<tested<<' '<<bad<<'\n';

 if(Delta==12 && slackPlus==0 && n==5)assert(tested==13440 && bad==5);
 if(Delta==12 && slackPlus==0 && n==6)assert(tested==5870592 && bad==0);

 if(Delta==11 && slackPlus==0 && n==5){
  assert(tested==55680 && bad==270 && smallBad==75);
  cout<<"D2_LOWER_EDGE_EXCEPTIONS "<<smallBad<<'\n';
 }
 if(Delta==11 && slackPlus==0 && n==6)assert(tested==10529792 && bad==0);

 if(Delta==10 && slackPlus==0 && n==6)assert(tested==17912832 && bad==30);
 return bad;
}
int main(int argc,char**argv){
 if(argc>1 && string(argv[1])=="strata"){
  for(int m=0;m<=5;m++)for(int C=m;C<=10;C++){
   long long expect=(m==2&&C==9)?60:
    C!=10?0:m==2?300:m==3?340:m==4?260:m==5?60:0;
   cout<<"m C "<<m<<' '<<C<<' ';
   assert(count(5,10,C,0,m)==expect);
  }
  for(int m:{6,7}){
   cout<<"m C "<<m<<" 10 ";
   assert(count(5,10,10,0,m)==(m==6?350:1050));
  }
  return 0;
 }
 int minD=argc>1?atoi(argv[1]):12,maxD=argc>2?atoi(argv[2]):12;
 for(int D=minD;D<=maxD;D++){
  for(int n:{4,5,6})count(n,D,n==4?21:(n==5?10:3),0);
 }
}
