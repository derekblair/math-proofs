#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
void need(bool p){if(!p) abort();}
struct Graph {
 int n, stamp=0; vector<array<int,3>> d; vector<int> seen;
 Graph(int n):n(n),d(4*n),seen(4*n){
  for(int i=0;i<n;i++){
   int a=(i+1)%n,b=(i+n-1)%n;
   d[i]={n+i,3*n+i,3*n+a};
   d[n+i]={i,2*n+i,2*n+b};
   d[2*n+i]={n+i,n+a,-1};
   d[3*n+i]={i,b,-1};
  }
 }
 void match(int u,int v){need(d[u][2]<0&&d[v][2]<0);d[u][2]=v;d[v][2]=u;}
 void unmatch(int u,int v){need(d[u][2]==v&&d[v][2]==u);d[u][2]=d[v][2]=-1;}
 // Exact: any path of length <=15 splits at a vertex reachable in
 // 7 edges from u and 8 from v. Bounds on arrays are cubic Moore bounds.
 bool far(int u,int v){
  array<int,800> q;
  int uid=++stamp,vid=++stamp, tail=1,head=0,limit=1;
  q[0]=u; seen[u]=uid;
  for(int h=0;h<7;h++){
   for(;head<limit;head++)for(int z:d[q[head]])if(z>=0&&seen[z]!=uid){
    seen[z]=uid;q[tail++]=z;
   }
   limit=tail;
  }
  if(seen[v]==uid)return false;
  q[0]=v;seen[v]=vid; tail=1;head=0;limit=1;
  for(int h=0;h<8;h++){
   for(;head<limit;head++)for(int z:d[q[head]])if(z>=0&&seen[z]!=vid){
    if(seen[z]==uid)return false;
    seen[z]=vid;q[tail++]=z;
   }
   limit=tail;
  }
  return true;
 }
};
uint64_t state=0x327948b409fa31deULL;
uint64_t rand64(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
int main(int argc,char**argv){
 int n=argc>=2?atoi(argv[1]):32768;need(n>=128&&n%4==0);
 Graph g(n); vector<int> p(n-2), unmatched(n-2), matched;
 iota(p.begin(),p.end(),2); for(int i=0;i<n;i++)if(i!=16&&i!=n/2)matched.push_back(i);
 unmatched=matched; matched.clear();
 for(int i=(int)p.size()-1;i>0;i--)swap(p[i],p[rand64()%(i+1)]);
 g.match(2*n,3*n+16);g.match(2*n+1,3*n+n/2);
 int swaps=0; for(int i:p){
  int u=2*n+i;
  bool ok=false; unsigned s=unmatched.size(),j=rand64()%s;
  for(unsigned trial=0;trial<min(64u,s);trial++,j=(j+1)%s){
   int v=3*n+unmatched[j];
   if(g.far(u,v)){g.match(u,v);ok=true;break;}
  }
  if(!ok && !matched.empty()){
   int v=3*n+unmatched[j];
   unsigned a0=rand64()%matched.size();
   for(unsigned z=0;z<matched.size();z++){
    int a=2*n+matched[(a0+z)%matched.size()],b=g.d[a][2];
    if(g.far(u,b)&&g.far(v,a)){
     // For both edges, old internal paths pair u-v,a-b or u-a,v-b.
     if(!g.far(u,a)&&!g.far(v,b))continue;
     g.unmatch(a,b);g.match(u,b);g.match(a,v);ok=true;swaps++;break;
    }
   }
  }
  if(!ok){fprintf(stderr,"stuck with %u unmatched\n",s);return 1;}
  unmatched[j]=unmatched.back();unmatched.pop_back();matched.push_back(i);
 }
 for(int i=0;i<n;i++){
  int u=2*n+i,v=g.d[u][2]; g.unmatch(u,v);need(g.far(u,v));g.match(u,v);
 }
 printf("n=%d switched=%d; every V edge has alternate distance >=16\n",n,swaps);
 if(argc>=3){FILE*f=fopen(argv[2],"w");need(f);for(int i=0;i<n;i++)fprintf(f,"%d\n",g.d[2*n+i][2]-3*n);fclose(f);}
}
