#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;
constexpr U keep=(1ull<<33)-1;
int n,x[14],pre[15];
U goals;
U pref0[14],pref1[14];
std::map<std::vector<int>,U> C;
bool bad(int v){return v==8||v==16||v==32;}
U extend(int start,int r,const U *a){
 U ans=r==start?1:a[r-1];
 for(int l=r;l>=start;l--){
   int weight=2+pre[r+1]-pre[l];
   if(weight>=33)break;
   ans|=(l>=start+2?a[l-2]:1)<<weight;
 }
 return ans&keep;
}
int orbit(){
 int period=n;
 for(int i=1;i<n;i++){
   int j=0;for(;j<n&&x[j]==x[(j+i)%n];j++);
   if(j<n&&x[j]>x[(j+i)%n])return 0;
   if(j==n&&period==n)period=i;
 }
 return period;
}
bool finish(){
 for(int i=1;i<n;i++){
   int len=2;for(int j=0;j<n-1;j++){
     len+=x[(i+j)%n]-2;
     if(bad(len))return false;
     if(len>32)break;
   }
 }
 if(pre[n]<33&&(goals&(1ull<<pre[n])))return false;
 // Missing at least one cyclic neighbor; both endpoint positions selected.
 // The occupied run crossing the boundary includes a prefix p and suffix q.
 // Each bordering gap is excluded and the middle is an independent path.
 for(int p=1;p<=n-2;p++){
   if(2+pre[p]+x[n-1]-4>=33)break;
   U mid[14]{};int s=p+1;
   for(int r=s;r<=n-3;r++)mid[r]=extend(s,r,mid);
   for(int q=1;q<=n-1-p;q++){
      int val=2+pre[p]+pre[n]-pre[n-q];
      if(val>=33)break;
      int r=n-q-2;
      if(((r>=s?mid[r]:1)<<val)&goals)return false;
   }
 }
 return true;
}
void walk(int j,const std::vector<int>& vals){
 for(int a:vals){
   if(j&&a<x[0])continue;
   x[j]=a;pre[j+1]=pre[j]+a-4;
   int t=2;bool no=false;
   for(int i=j;i>=0&&j-i<n-1;i--){
      t+=x[i]-2;if(bad(t)){no=true;break;}if(t>32)break;
   }
   if(no)continue;
   if(j<n-1){
     pref0[j]=extend(0,j,pref0);
     if(pref0[j]&goals)continue;
   }
   if(j){
     pref1[j]=extend(1,j,pref1);
     if(pref1[j]&goals)continue;
   }
   if(j<n-1){walk(j+1,vals);continue;}
   int m=orbit();if(!m||!finish())continue;
   std::vector<int> key(x,x+n);std::sort(key.begin(),key.end());C[key]+=m;
 }
}
int main(){
 std::vector<int> vals{19,18,17,15,14,13,12,11,10,9,7,6,5};
 for(int v:vals)if(v<=7){
   n=v;C.clear();goals=0;
   for(int d:{8,16,32})if(d>=n)goals|=1ull<<(d-n);
   walk(0,vals);
   U total=0,all=1;for(int i=0;i<n;i++)all*=vals.size();for(auto &[p,c]:C)total+=c;
   std::cout<<n<<" centered "<<all<<" surviving "<<total<<", "<<C.size()<<" multisets\n";
   for(auto &[p,c]:C){for(int k:p)std::cout<<k<<" ";std::cout<<": "<<c<<"\n";}std::cout.flush();
 }
}
