#include<cstdio>
#include<array>
#include<bit>
int main(){int vals[]={5,6,7,9,10};for(int k:{5,6,7,9,10}){std::array<int,10>a{}; int nn=0;for(;;){int sel=0; bool kill=false;for(int i=0;i<k&&!kill;i++){sel=2;for(int j=i;j<i+k-1;j++){sel+=vals[a[j%k]]-2;if(sel==8||sel==16||sel==32){kill=true;break;}}}if(!kill){int z[1024]={};for(unsigned m=0;m<(1u<<k);m++){if(m){unsigned b=std::countr_zero(m);z[m]=z[m&(m-1)]+vals[a[b]]-2;}unsigned rot=((m<<1)|(m>>(k-1)))&((1u<<k)-1);int l=k+z[m]-2*std::popcount(m&rot);if(l==8||l==16||l==32){kill=true;break;}}}if(!kill){nn++;int p=0,s=0,t=0;for(int i=0;i<k;i++){p+=a[i]==0;s+=a[i]==1;t+=a[i]==4;if((k==7||k==9)&&a[i]!=1&&a[i]!=4)return 1;}if(k==6&&p&&(p>2||!t))return 2;
int r=0,q=0;for(int i=0;i<k;i++){r+=a[i]==2;q+=a[i]==3;}
if(k==5&&p)return 5;
if(k==6&&t&&(!r||(q+t)<2))return 6;
if(k==6&&!t&&(p||q<2))return 7;if(k==5&&!t&&s!=5){int h=0,v=0;for(int i=0;i<k;i++){h+=a[i]==2;v+=a[i]==3;}if(h<2||v<2)return 3;}}int i=0;while(i<k&&++a[i]==5)a[i++]=0;if(i==k)break;}if(k==10&&nn)return 4;printf("%d %d\n",k,nn);}}
