#include <array>
#include <iostream>
#include <algorithm>
#include <vector>
using namespace std;
int main(){
int best=-1; array<int,12> row{};
for(int d5=0;d5<=21;d5++)for(int d6=0;d6+d5<=21;d6++)
for(int d7=0;d7+d6+d5<=21;d7++)for(int d9=0;d9+d7+d6+d5<=21;d9++)
for(int d10=0;d10+d9+d7+d6+d5<=21;d10++){
 int D=d5+d6+d7+d9+d10;if(D<3||d10==0)continue;
 vector<int> pool;
 for(int i=0;i<d5;i++)pool.push_back(5);
 for(int i=0;i<d6;i++)pool.push_back(6);
 for(int i=0;i<d7;i++)pool.push_back(7);
 for(int i=0;i<d9;i++)pool.push_back(9);
 for(int i=0;i<d10;i++)pool.push_back(10);
 if(D>pool[0]+pool[D-1]+pool[D-2]-9)continue;
 int high=0;
 for(int k:pool){
   if(k<9)high+=D>k+8?2:D>k+5?1:0;
 }
 if(high>9*d9+10*d10)continue;
 int top=pool[D-1]+pool[D-2];
 auto cap=[&](int k,int count){return count*max(0,min(k-2,k+top-9-D));};
 int c6=cap(6,d6),c7=cap(7,d7),c9=cap(9,d9),c10=cap(10,d10);
 for(int h1=0;h1<=c10;h1++)for(int a=0;a<=(c6+2*h1)/5;a++)
 for(int b=0;b<=min(c7,c9)/2;b++)
 for(int c=0;c+h1<=c10;c++){
   int rem=d5+a+b+c-d7-3*d9-4*d10-6;
   for(int m=0;3*m<=rem;m++){
     int l=rem-3*m;
     if(h1+2*b>c7+7*l)continue;
     int z=max(0,c+2*h1-c10);
     int cap0=min({c9+9*m-2*b-z,c6+c7+7*l+c9+9*m+c10-h1-5*(a+b+c),c6+h1+c7+c9+9*m+c10-5*(a+b+c)});
     
     if(cap0<0)continue;
     int h0=cap0/2;
     int n=2*(D+a+b+c+h0+h1+l+m)-2;
     if(n>best){best=n;row={d5,d6,d7,d9,d10,a,b,c,h0,h1,l,m};}
   }
 }
}
cout<<"bound "<<best;for(int x:row)cout<<" "<<x;cout<<"\n";
}
