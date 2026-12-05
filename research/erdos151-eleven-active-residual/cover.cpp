#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
unsigned adj[13];
bool bip(unsigned x) {
 unsigned todo=x,c0=0,c1=0;
 while(todo){
  unsigned q=todo&-todo;
  bool p=false;
  while(q){
   if(q&(p?c0:c1))return false;
   if(p)c1|=q;else c0|=q;
   todo&=~q; unsigned z=0;
   for(;q;q&=q-1)z|=adj[countr_zero(q)];
   if(z&(p?c1:c0))return false;
   q=z & todo;
   p=!p;
  }
 }
 return true;
}
bool cover(unsigned set,int k);
bool indep(unsigned full,unsigned chosen,unsigned avail,int k){
 if(!avail)return cover(full^chosen,k-1);
 unsigned bit=avail&-avail;int i=countr_zero(bit);avail^=bit;
 return indep(full,chosen|bit,avail&~adj[i],k)||indep(full,chosen,avail,k);
}
bool cover(unsigned set,int k){
 if(popcount(set)<=k)return true;
 if(k==2)return bip(set);
 unsigned bit=set&-set;
 return indep(set,bit,(set^bit)&~adj[countr_zero(bit)],k);
}
int main(){
 string g;long long all=0,four=0,fail=0;
 while(cin>>g){
  ++all;int n=g[0]-63;
  for(int i=0;i<n;i++)adj[i]=0;
  int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)
   if((g[1+k/6]-63)&(32>>(k%6))){adj[i]|=1u<<j;adj[j]|=1u<<i;}
  bool is4=false;
  for(int i=0;i<n&&!is4;i++)for(int j=i+1;j<n&&!is4;j++)if((adj[i]>>j)&1)
   for(int p=j+1;p<n&&!is4;p++)if(((adj[i]&adj[j])>>p)&1)
    if((adj[i]&adj[j]&adj[p])>>(p+1))is4=true;
  if(is4){++four;continue;}
  if(!cover((1u<<n)-1,4)){++fail;cout<<"BAD "<<g<<"\n";}
 }
 cout<<"graphs "<<all<<" K4 "<<four<<" non-four "<<fail<<"\n";
}
