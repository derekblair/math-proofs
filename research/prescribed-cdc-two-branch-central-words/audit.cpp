#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
// All six coordinates explicitly encoded; different state kernel and
// check split fibers by occupancy per fixed merged load.
using Paths=array<vector<int>,4>;
int present[4][4096],which[4096],ep;
Paths extend(Paths const&p,int m) {
 ++ep;Paths q;
 for(int a=1;a<=3;a++)for(int load:p[a])for(int b=1;b<=3;b++)if(b!=a) {
  int t=load^((a^b)<<(2*m));
  if(present[b][t]!=ep)present[b][t]=ep,q[b].push_back(t);
 }
 return q;
}
bool hasFiber(Paths const&p,int k) {
 for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)for(int c=1;c<=3;c++) {
  for(int x:p[c]){
   int y=x^(((x>>(2*a))&3)*((1<<(2*a))|(1<<(2*b))));
   if(++which[y]==4){for(int i:p[c])which[i^(((i>>(2*a))&3)*((1<<(2*a))|(1<<(2*b))))]=0;return true;}
  }
  for(int x:p[c])which[x^(((x>>(2*a))&3)*((1<<(2*a))|(1<<(2*b))))]=0;
 }
 return false;
}
bool intervals(string const&w) {
 bool seen[6][6]={};
 int n=w.size();
 for(int k=2;k<n-1;k++){
  for(int a=0;a<k-1;a++)if(w[a]!=w[k-2])seen[w[a]-'0'][w[k-2]-'0']=seen[w[k-2]-'0'][w[a]-'0']=true;
  if(seen[w[k]-'0'][w[n-1]-'0'])return true;
 }
 return false;
}
array<long long,24> st{},yes{},no{};
string deepest;
array<int,7> maxBySupport{};
void search(string &w,int k,Paths const &p) {
 auto n=w.size();++st[n];
 if(hasFiber(p,k)){++yes[n];return;}
 ++no[n];maxBySupport[k]=max(maxBySupport[k],int(n));
 if(n>deepest.size())deepest=w;
 for(int m=0;m<min(k+1,6);m++){
  char x='0'+m;if(n>=2&&w[n-2]==x&&w[n-1]==x)continue;
  w.push_back(x);
  if(!intervals(w))search(w,k+(m==k),extend(p,m));
  w.pop_back();
 }
}
int main(){
 string init;Paths p;p[1].push_back(0);search(init,0,p);
 cout<<"max "<<deepest.size()<<" first example "<<deepest<<"\n";
 cout<<"max by support:";for(int k=1;k<=6;k++)cout<<" "<<maxBySupport[k];cout<<"\n";
 for(int i=0;i<24;i++)if(st[i])cout<<i<<" "<<st[i]<<" "<<yes[i]<<" "<<no[i]<<"\n";
}
