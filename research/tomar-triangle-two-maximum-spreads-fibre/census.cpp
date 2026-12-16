#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int main(){
 array<int,28> e{}; int j=0;for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)e[j++]=(1<<a)|(1<<b);
 const int label[3]={3,5,9},depth[6]={3,5,6,9,10,12};
 auto q=[&](int label,int i){for(int t=0;t<6;t++)if(depth[t]==label)return 1<<(2*t+i);return 0;};
 map<pair<int,int>,int> res;
 for(int rank=0,X,Y,Z;cin>>X>>Y>>Z;rank++){
  int codes[3]={X,Y,Z},Z0[12],D[12];
  for(int k=0;k<12;k++){
   int i=k/4,b=k%4;Z0[k]=e[(codes[i]>>(5*b))&31];D[k]=q(label[i],b/2)|q(15^label[i],b%2);
  }
  vector<int> fs[3];
  // Independently use every unordered four-subset of the twelve literal lines.
  for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++)for(int d=c+1;d<12;d++){
   int z=Z0[a]|Z0[b]|Z0[c]|Z0[d],r=D[a]|D[b]|D[c]|D[d];
   if(z!=255||popcount((unsigned)r)!=8)continue;
   for(int i=0;i<3;i++)if(!(r&(q(label[i],0)|q(label[i],1)|q(15^label[i],0)|q(15^label[i],1))))
    fs[i].push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));
  }
  int non=0,p=0;for(int i=0;i<3;i++)if(!fs[i].empty())non++;
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
   bool yes=false;for(int x:fs[i])for(int y:fs[j])if(popcount((unsigned)(x&y))<=1)yes=true;
   if(yes)p++;
  }
  res[{non,p}]++;
  if(p)cout<<rank<<" "<<fs[0].size()<<" "<<fs[1].size()<<" "<<fs[2].size()<<"\n";
 }
 cout<<"SUMMARY [";bool first=true;
 for(auto [k,n]:res){if(!first)cout<<", ";first=false;cout<<"(("<<k.first<<", "<<k.second<<"), "<<n<<")";} cout<<"]\n";
}
