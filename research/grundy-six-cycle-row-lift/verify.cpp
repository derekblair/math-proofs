#include <bits/stdc++.h>
using namespace std;
int fill(const vector<int>& a,int s,int ban=-1){for(;;){int t=s;for(int i=0;i<(int)a.size();i++)if(i!=ban){int u=a[i]&~s;if(u&&!(u&(u-1)))t|=u;}if(t==s)return s;s=t;}}
bool walk(const vector<int>& a,int x,int y,int l,int seen){if(!l)return x==y;if(x==y)return false;for(int m=a[x]&~seen;m;m&=m-1){int z=__builtin_ctz(m);if(walk(a,z,y,l-1,seen|(1<<z)))return true;}return false;}

void fixture(){
 const vector<pair<int,int>> E={{0,1},{0,4},{0,7},{0,8},{0,11},{1,2},{2,3},{2,6},{2,9},{2,10},{3,4},{4,5},{4,11},{5,6},{6,7},{7,8},{8,9},{9,10},{10,11}};
 vector<int>a(12);for(auto [i,j]:E){a[i]|=1<<j;a[j]|=1<<i;}
 for(int i=0;i<12;i++){assert(__builtin_popcount((unsigned)a[i])>=2);for(int j=i+1;j<12;j++)assert(__builtin_popcount((unsigned)(a[i]&a[j]))<=1);}
 const int x=1,y=3,all=(1<<12)-1;
 assert(!(a[x]&(1<<y))&&walk(a,x,y,4,1<<x));
 int opt=0;for(int s=0;s<=all;s++)if(__builtin_popcount((unsigned)s)<=2&&fill(a,s)==all){
  assert(__builtin_popcount((unsigned)s)==2);opt++;
  assert(!(fill(a,s|(1<<y),y)&(1<<x))&&!(fill(a,s|(1<<x),x)&(1<<y)));
 }assert(opt==19);
 vector<int>b=a;b.resize(14);b[x]|=1<<12;b[y]|=1<<13;b[12]=(1<<x)|(1<<13);b[13]=(1<<y)|(1<<12);
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)assert(__builtin_popcount((unsigned)(b[i]&b[j]))<=1);
 for(int i=-1;i<14;i++)assert(fill(b,i<0?0:1<<i)!=(1<<14)-1);
 assert(fill(b,(1<<0)|(1<<4))==(1<<14)-1);
 cout<<"12-vertex converse failure: 19 minimum host seeds, z(H)=z(G)=2, gain 2, neither lift orientation\n";
}

int main(){fixture();long hosts=0,total=0,c[4][2][2]={},leastSlack=100; string ex;for(int n=3;n<=7;n++){vector<pair<int,int>> e;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)e.push_back({x,y});int all=(1<<n)-1;vector<vector<int>> seeds(n+3);for(int s=0;s<1<<(n+2);s++)seeds[__builtin_popcount((unsigned)s)].push_back(s);for(int m=0;m<1<<e.size();m++){vector<int>a(n);for(int j=m;j;j&=j-1){auto [x,y]=e[__builtin_ctz(j)];a[x]|=1<<y;a[y]|=1<<x;}bool ok=true;for(int x=0;x<n&&ok;x++){if(__builtin_popcount((unsigned)a[x])<2){ok=false;break;}for(int y=x+1;y<n;y++)if(__builtin_popcount((unsigned)(a[x]&a[y]))>1){ok=false;break;}}if(!ok)continue;hosts++;
vector<pair<int,int>> P;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!(a[x]&(1<<y))&&walk(a,x,y,4,1<<x))P.push_back({x,y});if(P.empty())continue;
vector<int> opt;int z=0;for(;opt.empty();z++){for(int s:seeds[z])if(s<=all&&fill(a,s)==all)opt.push_back(s);}z--;for(auto [x,y]:P){total++;vector<int>b=a;b.resize(n+2);b[x]|=1<<n;b[y]|=2<<n;b[n]=(1<<x)|(2<<n);b[n+1]=(1<<y)|(1<<n);
bool lift=false,ep=false;for(int s:opt){bool f=(fill(a,s|(1<<y),y)&(1<<x))!=0;bool g=(fill(a,s|(1<<x),x)&(1<<y))!=0;assert(f==(fill(b,s|(1<<n))==((1<<(n+2))-1)));assert(g==(fill(b,s|(2<<n))==((1<<(n+2))-1)));lift|=f||g;ep|=s&((1<<x)|(1<<y));}
int zo=0;bool found=false;for(;!found;zo++)for(int s:seeds[zo])if(fill(b,s)==(1<<(n+2))-1){found=true;break;}zo--;int gain=z+2-zo;assert(gain>=0&&gain<=3);assert(!lift||gain>=1);c[gain][lift][ep]++;
if(gain>0&&!lift&&ex.empty()){ostringstream o;o<<"n="<<n<<" x,y="<<x<<","<<y<<" z,znew="<<z<<","<<zo<<" edges=";for(int k=0;k<(int)e.size();k++)if(m>>k&1)o<<e[k].first<<e[k].second<<" ";ex=o.str();}
if(gain==0){int g=n-z;leastSlack=min<long>(leastSlack,(g+2)*(g+4)-8*n);}
}}}
assert(hosts==13193&&total==132720&&leastSlack==24);
assert(c[0][0][0]==7560&&c[1][1][0]==5040&&c[1][1][1]==360&&c[2][1][1]==119760);
cout<<hosts<<" "<<total<<" minSlackTimes8="<<leastSlack<<"\n";for(int i=0;i<4;i++)for(int l=0;l<2;l++)for(int ep=0;ep<2;ep++)if(c[i][l][ep])cout<<i<<" "<<l<<" "<<ep<<" "<<c[i][l][ep]<<"\n";cout<<ex<<"\n";}
