#include <bits/stdc++.h>
using namespace std;
constexpr int N=198;
bool D(int x){return x>=4&&!(x&(x-1));}
struct Pair {int r;bool power;};
int main(){
 array<int,5>S;int before=0,after=0;
 int kcap,cap;
 while(cin>>S[0]>>S[1]>>S[2]>>S[3]>>S[4]>>kcap>>cap){
  int L=S[4];
  if(S[0]<=1)abort();
  ++before;
  array<int,5>delta={0,L-S[3],L-S[2],L-S[1],L-S[0]};
  array<vector<Pair>,N> O;
  array<bool,N> pow{};
  static int dif[N][N];
  for(int i=0;i<=L;i++)fill(dif[i],dif[i]+L+1,0);
  auto record=[&](span<const int> V,int p,int q){
   for(int v:V){
    for(int t=0;t+V.back()<=L;t++){
     dif[v+t][p+t]++;dif[v+t][q+t]--;
    }
   }
  };
  for(int k=1;k<=L;k++){
   for(int d:delta){
    int w=k-d;
    if(w<2||D(w+k))continue;
    bool f=d>0&&(w==2||D(w));
    O[k].push_back({w-2,f});
    if(f)pow[k]=true;
   }
   if(pow[k]||(k>1&&find(delta.begin(),delta.end(),k-1)!=delta.end()&&!D(k+1))){
    array<int,2>V={0,k};record(V,0,k);
   }
  }
  for(int u=1;u<L;u++)for(int v=1;u+v<=L;v++){
   int w=u+v;
   if(!pow[u]&&!pow[v]&&!pow[w])continue;
   int F=0,target=int(pow[u])|(int(pow[v])<<1)|(int(pow[w])<<2);
   for(auto [ab,p]:O[u])for(auto [bc,q]:O[v])for(auto [ac,r]:O[w]){
    if((p||q||r)&&(ab+bc+ac)%2==0&&ab+bc>=ac&&ab+ac>=bc&&bc+ac>=ab)
      F|=int(p)|(int(q)<<1)|(int(r)<<2);
   }
   if(F&~target)abort();
   if(!F)continue;
   array<int,3>V={0,u,w};
   if(F&1)record(V,0,u);
   if(F&2)record(V,u,w);
   if(F&4)record(V,0,w);
  }
  array<bitset<N>,N> C;
  for(int i=0;i<=L;i++){
   int b=0;
   for(int p=0;p<L;p++){b+=dif[i][p];if(b>0)C[p].set(i);}
  }
  vector<vector<int>> pass;
  auto test=[&](vector<int> g,const bitset<N>& cov){
   if(cov.count()!=unsigned(L+1))return;
   auto r=g;
   reverse(r.begin(),r.end());
   for(int &x:r)x=L-1-x;
   if(g<=r)pass.push_back(g);
  };
  for(int p=0;p<L;p++) {
   if(kcap==1)test({p},C[p]);
   else for(int q=p+1;q<L;q++) {
    if(kcap==2)test({p,q},C[p]|C[q]);
    else for(int r=q+1;r<L;r++)test({p,q,r},C[p]|C[q]|C[r]);
   }
  }
  if(!pass.empty()){
   ++after;for(int x:S)cout<<x<<" ";cout<<kcap<<" "<<cap<<" "<<pass.size();
   for(auto &R:pass)for(int gap:R)cout<<" "<<gap;
   cout<<"\n";
  }
 }
 cerr<<before<<" tested; "<<after<<" supported at one to three open gap stabs\n";
}
