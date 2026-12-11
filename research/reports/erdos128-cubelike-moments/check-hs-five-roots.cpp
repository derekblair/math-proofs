#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <numeric>
using namespace std;
const int L=32, K=L+L*(L+1)/2;
struct Key{array<unsigned short,K> s{};bool operator==(const Key& o)const{return s==o.s;}};
struct Hash{size_t operator()(const Key& a)const{size_t h=0;for(auto x:a.s)h=h*65537+x;return h;}};
struct State{array<int,4> roots;int ct;};
int E[L][L],N[L],ids[L],costs[L],all[L],k,at,frac;
long long iterations=0; int W=0,lim=200;vector<int> selected;
bool test(int c,int u,int v,int need){
 // t is selected mass of the possible nonzero fractional cell.
 long long a=N[0]?N[0]:1,b=frac<0?1:N[frac];
 long long lo=max(0,need-N[0]),hi=min(need,frac<0?0:N[frac]);
 if(lo>hi)return false;
 long long dd=a*a*b, ex=frac<0?0:E[0][frac];
 // Cost = c + u*(need-t)/a + v*t/b + e00*(need-t)^2/a^2 + ex*(need-t)*t/(a*b).
 long long A=b*E[0][0]-a*ex;
 long long B=-u*a*b+v*a*a-2*need*b*E[0][0]+need*a*ex;
 long long C=(c-lim)*dd+u*need*a*b+E[0][0]*need*need*b;
 if((A*lo+B)*lo+C<=0||(A*hi+B)*hi+C<=0)return true;
 return A>0&&2*A*lo<-B&&-B<2*A*hi&&4*A*C<=B*B;
}
bool dfs(int i,int rem,int val,int sum){
 iterations++;
 int cap=N[0]+(frac<0?0:N[frac]);
 if(rem<0||rem>sum+cap||val>lim)return false;
 if(i==k)return test(val,costs[0],frac<0?0:costs[frac],rem);
 // Fractional knapsack relaxation: ignore interactions between remaining vertices.
 // Drop before branching when the required filling already exceeds the target.
 if(i%3==0 && k-i>=6){
  int jn=0; pair<int,int> c[L+1];
  for(int j=i;j<k;j++)c[jn++]={costs[ids[j]],N[ids[j]]};
  if(N[0])c[jn++]={costs[0],N[0]};
  if(frac>=0)c[jn++]={costs[frac],N[frac]};
  sort(c,c+jn,[](auto a,auto b){return a.first*b.second<b.first*a.second;});
  int left=rem,base=val;
  for(int j=0;j<jn&&left>0;j++){
   auto [x,y]=c[j];
   if(left<=y){if(base*y+left*x>lim*y)return false;break;}
   base+=x;left-=y;if(base>lim)return false;
  }
 }
 int a=ids[i];int next=val+costs[a];
 if(next<=lim&&rem>=N[a]){
  for(int j=0;j<L;j++)costs[j]+=E[a][j];
  if(dfs(i+1,rem-N[a],next,sum-N[a])){selected.push_back(a);return true;}
  for(int j=0;j<L;j++)costs[j]-=E[a][j];
 }
 return dfs(i+1,rem,val,sum-N[a]);
}
int main(int argc,char** argv){
 if(argc>1)lim=atoi(argv[1]);
 int n,m; cin>>n>>m;
 vector<pair<int,int>> edges; bool A[100][100]={}; int ix[L][L];
 for(int i=0,t=L;i<L;i++)for(int j=i;j<L;j++)ix[i][j]=ix[j][i]=t++;
 for(int k=0,u,v;k<m;k++){cin>>u>>v;A[u][v]=A[v][u]=1;edges.push_back({u,v});}
 unordered_map<Key, State, Hash> U;
 for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
  Key key; int s[100];
  for(int v=0;v<n;v++){s[v]=A[0][v]+2*A[a][v]+4*A[b][v]+8*A[c][v]+16*A[d][v];key.s[s[v]]++;}
  for(auto [v,w]:edges)key.s[ix[s[v]][s[w]]]++;
  auto [p,f]=U.try_emplace(key,State{{a,b,c,d},0});p->second.ct++;
 }
 int count=0,rootcount=0; cout<<"quotients "<<U.size()<<endl;
 for(auto& [key,state]:U){
  rootcount+=state.ct;count++;
  fill(all,all+L,0);W=0;
  for(int i=0;i<L;i++){N[i]=key.s[i];if(i&&N[i])all[W++]=i;for(int j=0;j<L;j++)E[i][j]=key.s[ix[i][j]];}
  sort(all,all+W,[](int a,int b){return N[a]>N[b];});
  for(int j=-1;j<W;j++){
   frac=j>=0?all[j]:-1; k=0;int sum=0;fill(costs,costs+L,0);
   for(int y=0;y<W;y++)if(y!=j){ids[k++]=all[y];sum+=N[all[y]];}
   selected.clear();
   if(dfs(0,n/2,0,sum)){
    cout<<"witness";for(int x:state.roots)cout<<" "<<x;
    cout<<" frac "<<frac<<" full";for(int x:selected)cout<<" "<<x;cout<<" after "<<count<<" states and "<<iterations<<" calls\n";
    return 0;
   }
  }
  if(count%100==0)cout<<"progress "<<count<<" "<<iterations<<endl;
 }
 cout<<"no witness "<<lim<<" "<<count<<" "<<rootcount<<" "<<iterations<<endl;
}
