#include <bit>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using u=uint64_t;
int n,w[13],v[]={5,6,7,9,10,11,12,13};
std::map<std::vector<int>,u> result;
bool bad(int x){return x==8||x==16||x==32;}
bool rim_ok(){
 for(int a=0;a<n;a++){
   int x=2;
   for(int j=0;j<n-1;j++){x+=w[(a+j)%n]-2;if(bad(x))return false;if(x>32)break;}
 }
 return true;
}
bool exact(int start,int target){
 // Enumerate by runs of selected positions. Empty subsets give only the center.
 // A selected run of length r contributes 2 + sum(a_i-4) when it has bordering zeros.
 // We anchor at an absent vertex, so no wrap correction is needed in this search.
 for(int zero=0;zero<n;zero++){
   auto search=[&](auto&& self,int i,int g)->bool{
     if(!g)return true;
     if(i>=n||g<3)return false;
     if(self(self,i+1,g))return true;
     int t=g-2;
     for(int j=i;j<n;j++){
       t-=w[(zero+j)%n]-4;
       if(t<0)break;
       if(self(self,j+2,t))return true;
     }
     return false;
   };
   // Permit all anchors. Existence, not multiplicity, is the criterion.
   if(search(search,start,target))return true;
 }
 int all=0;for(int i=0;i<n;i++)all+=w[i]-4;return all==target;
}
int orbit(){
 int period=n;
 for(int i=1;i<n;i++){
   int j=0; for(;j<n&&w[j]==w[(j+i)%n];j++);
   if(j<n&&w[j]>w[(j+i)%n])return 0;
   if(j==n&&period==n)period=i;
 }
 return period;
}
void walk(int j){
 if(j==n){
   int oc=orbit();if(!oc||!rim_ok())return;
   for(int z:{8,16,32})if(z>=n&&exact(1,z-n))return;
   auto r=std::vector<int>(w,w+n);std::sort(r.begin(),r.end());result[r]+=oc;return;
 }
 for(int a:v){
   if((j&&a<w[0])||bad(n+a-2))continue;
   w[j]=a;
   bool stop=false;int x=2;
   for(int i=j;i>=0&&j-i<n-1;i--){x+=w[i]-2;if(bad(x)){stop=true;break;}if(x>32)break;}
   if(stop)continue;
   for(int i=0;i<j;i++)if(bad(n+a+w[i]-4-2*(j-i==1||(i==0&&j==n-1)))){stop=true;break;}
   if(!stop)walk(j+1);
 }
}
int main(int argc,char**argv){
 for(int k=13;k>=5;k--)if(k!=8&&(argc==1||k==std::stoi(argv[1]))){
   n=k;result.clear();walk(0);
   u full=1,count=0;for(int i=0;i<n;i++)full*=8;for(auto &[p,c]:result)count+=c;
   std::cout<<n<<" centered "<<full<<" surviving "<<count<<", "<<result.size()<<" multisets\n";
   for(auto &[p,c]:result){for(int z:p)std::cout<<z<<" ";std::cout<<": "<<c<<"\n";}std::cout.flush();
 }
}
