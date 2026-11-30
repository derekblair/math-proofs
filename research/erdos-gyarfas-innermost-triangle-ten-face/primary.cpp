#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int main(){
 for(int k:{5,6,7,9,10}){
 int goal=1;for(int i=0;i<k;i++)goal*=5;
 map<vector<int>,long> survivors;
 for(int w=0;w<goal;w++){
   int W[]={5,6,7,9,10},z=w;vector<int>a(k);
   for(int i=0;i<k;i++){a[i]=W[z%5];z/=5;}
   bool found=false;
   for(int s=0;s<k&&!found;s++){
       int L=2;for(int j=0;j<k-1;j++){L+=a[(s+j)%k]-2;if(L==8||L==16||L==32){found=true;break;}if(L>32)break;}
   }
   for(int m=0;m<(1<<k)&&!found;m++){
       int L=k;for(int i=0;i<k;i++)if(m>>i&1){L+=a[i]-2;if(m>>((i+1)%k)&1)L-=2;}
       if(L==8||L==16||L==32)found=true;
   }
   if(!found){sort(a.begin(),a.end());survivors[a]++;}
 }
 cout<<k<<" survivormultisets "<<survivors.size()<<"\n";
 for(auto &[a,n]:survivors){for(int i:a)cout<<i;cout<<" "<<n<<"\n";}
 }
}
