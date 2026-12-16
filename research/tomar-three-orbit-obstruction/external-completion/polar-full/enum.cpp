#include <bits/stdc++.h>
using namespace std;
using W=unsigned __int128;
int bit(W v){return uint64_t(v)?__builtin_ctzll(uint64_t(v)):64+__builtin_ctzll(uint64_t(v>>64));}
int cnt(W v){return __builtin_popcountll(v)+__builtin_popcountll(v>>64);}
W adj[117]; vector<W> cs;
void go(W C,W s,int k){if(!k){cs.push_back(s);return;}for(;cnt(C)>=k;){int x=bit(C);W q=W(1)<<x;C^=q;go(C&adj[x],s|q,k-1);}}
int B(array<int,6>x,array<int,6>y){int r=0;for(int i=0;i<6;i+=2)r+=x[i]*y[i+1]+y[i]*x[i+1];return r%3;}
int main(){
 vector<array<int,6>> P;
 for(int i=1;i<729;i++){array<int,6>x;int a=i;for(int&u:x){u=a%3;a/=3;}if(*find_if(x.begin(),x.end(),[](int t){return t;})==1&&B(x,x)==2)P.push_back(x);}
 assert(P.size()==117);
 for(int i=0;i<117;i++)for(int j=0;j<117;j++)if(i!=j&&B(P[i],P[j]))adj[i]|=W(1)<<j;
 go((W(1)<<117)-1,0,9);cerr<<"cs "<<cs.size()<<endl;
 for(W x:cs){while(x){int i=bit(x);x^=W(1)<<i;cout<<i<<" ";}cout<<"\n";}
}
