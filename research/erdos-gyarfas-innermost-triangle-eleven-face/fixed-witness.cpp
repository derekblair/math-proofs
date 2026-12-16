#include<cstdio>
#include<array>
#include<bit>
bool survives(int k,const std::array<int,11>& a){
 for(int i=0;i<k;i++){int l=2;for(int j=0;j<k-1;j++){l+=a[(i+j)%k]-2;if(l==8||l==16||l==32)return false;if(l>32)break;}}
 int z[2048]={};unsigned all=(1u<<k)-1;
 for(unsigned m=0;m<=all;m++){if(m)z[m]=z[m&(m-1)]+a[std::countr_zero(m)]-2;unsigned rot=((m<<1)|(m>>(k-1)))&all;int l=k+z[m]-2*std::popcount(m&rot);if(l==8||l==16||l==32)return false;}
 return true;
}
int main(){int v[]={5,6,7,9,10,11};for(int k:{5,6,7,9,10,11})for(int first:{5,6}){if(first==6&&k!=10)continue;std::array<int,11> a{},in{}; a[0]=first;long cases=0,good=0;
for(;;){int p=first==5,t=0;for(int i=1;i<k;i++){a[i]=v[in[i]];p+=a[i]==5;t+=a[i]==10;}if(k!=6||!t||p>2){cases++;if(survives(k,a))good++;}int i=1;while(i<k&&++in[i]==6)in[i++]=0;if(i==k)break;}
printf("center %d fixed %d forbidden-profile candidates %ld survivors %ld\n",k,first,cases,good);fflush(stdout);if(good)return 1;}}
