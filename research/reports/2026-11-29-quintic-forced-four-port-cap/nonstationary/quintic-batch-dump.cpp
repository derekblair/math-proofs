#define main borrowed_main
#include "quintic-shared-full-sector.cpp"
#undef main
using U=uint32_t;
vector<array<int,25>> perms;
U ren(U x,int p){U y=0;while(x){int a=__builtin_ctz(x);x&=x-1;y|=1u<<perms[p][a];}return y;}
struct Back {int p,b;U preimage;};
void setup(){
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)S.push_back({(1<<a)|(1<<b),{{{a,b},{-1,-1}}}});
 for(int m=0;m<5;m++){
  int v[4],c=0;for(int i=0;i<5;i++)if(i!=m)v[c++]=i;
  for(int i=1;i<4;i++){vector<int>w;for(int j=1;j<4;j++)if(j!=i)w.push_back(v[j]);
    S.push_back({31^(1<<m),{{{v[0],v[i]},{w[0],w[1]}}}});}
 }
 for(int i=0;i<25;i++)at[S[i].mask].push_back(i);
 array<int,5> P;iota(P.begin(),P.end(),0);
 do{
  array<int,25> a;
  for(int i=0;i<25;i++){
   vector<pair<int,int>> e;
   for(auto [x,y]:S[i].pairs)if(x>=0){x=P[x];y=P[y];if(x>y)swap(x,y);e.emplace_back(x,y);}
   sort(e.begin(),e.end());a[i]=-1;
   for(int j=0;j<25;j++){
    bool ok=true;
    for(int t=0;t<(int)e.size();t++)if(e[t]!=S[j].pairs[t])ok=false;
    if(e.size()==1&&S[j].pairs[1].first>=0)ok=false;
    if(ok){a[i]=j;break;}
   }
   if(a[i]<0)abort();
  }
  perms.push_back(a);
 }while(next_permutation(P.begin(),P.end()));
}
int maxF=0,maxB=0;long long pairs=0,arcsCount=0;
bool search(Mat T){
 U row[25]={},col[25]={},doubleweight[25]={};
 for(int i=0;i<25;i++)for(int j=0;j<25;j++)if(T[i][j]){
  row[i]|=1u<<j;col[j]|=1u<<i;
  if(T[i][j]>=2)doubleweight[i]|=1u<<j;
 }
 auto image=[&](U x,const U*c){U y=0;while(x){int i=__builtin_ctz(x);x&=x-1;y|=c[i];}return y;};
 U cap=((1u<<25)-1)^((1u<<10)-1);
 vector<U> f{cap},post{image(cap,row)},b{cap};
 vector<array<int,120>> fp;
 vector<vector<Back>> bg(1);
 unordered_map<U,int> fid{{cap,0}},bid{{cap,0}};
 for(int t=0;t<(int)f.size();t++){
  array<int,120> g;
  for(int p=0;p<120;p++){U z=ren(post[t],p);auto[r,ins]=fid.emplace(z,f.size());
   if(ins){f.push_back(z);post.push_back(image(z,row));}
   g[p]=r->second;
  }
  fp.push_back(g);
 }
 for(int t=0;t<(int)b.size();t++){
  array<U,120> inv{};
  // Direct preimage because each p is a permutation.
  for(int p=0;p<120;p++){
   U z=0;for(int i=0;i<25;i++)if(b[t]>>perms[p][i]&1)z|=1u<<i;
   U y=image(z,col);auto[r,ins]=bid.emplace(y,b.size());
   if(ins){b.push_back(y);bg.emplace_back();}
   bg[r->second].push_back({p,t,z});
  }
 }
 maxF=max(maxF,(int)f.size());maxB=max(maxB,(int)b.size());
 int D=b.size();
 vector<unsigned char> seen(f.size()*D,0);
 vector<int> cur;
 vector<int> chosen;
 auto dfs=[&](auto self,int a,int bb)->bool{
  int node=a*D+bb;
  if(seen[node]){
   if(seen[node]==1){
    cout<<"CYCLE starts "<<node<<" forward "<<f[a]<<" backward "<<b[bb]<<" seams ";
    auto it=find(cur.begin(),cur.end(),node);
    for(int i=it-cur.begin();i<(int)chosen.size();i++)cout<<chosen[i]<<",";
    cout<<endl; return true;
   }
   return false;
  }
  U live=f[a]&b[bb];if(!live)return false;
  ++pairs;seen[node]=1;cur.push_back(node);
  int n0=__builtin_popcount(live);
  for(auto z:bg[bb]){
   U out=post[a]&z.preimage;
   if(__builtin_popcount(out)!=n0)continue;
   bool ok=true;
   for(U x=live;x;x&=x-1){int i=__builtin_ctz(x);U p=row[i]&out;
    if(!p||(p&(p-1))||(p&doubleweight[i])){ok=false;break;}
   }
   if(ok){++arcsCount;chosen.push_back(z.p);if(self(self,fp[a][z.p],z.b))return true;chosen.pop_back();}
  }
  cur.pop_back();seen[node]=2;return false;
 };
 for(int i=0;i<(int)f.size();i++)for(int j=0;j<D;j++)if(dfs(dfs,i,j))return true;
 return false;
}

bool connclose(int n, const vector<pair<int,int>>&E){
 int g[16]={},N=n+2,total=(1<<N)-1;
 auto edge=[&](int a,int b){g[a]|=1<<b;g[b]|=1<<a;};
 for(auto[a,b]:E)edge(a,b);
 for(int i=n-5;i<n;i++){edge(i,n);edge(i,n+1);}
 for(int z=0;z<=total;z++)if(__builtin_popcount(z)<5){
  int available=total^z,seen=available&-available,x=seen;
  while(x){int p=__builtin_ctz(x);x&=x-1;int add=g[p]&available&~seen;seen|=add;x|=add;}
  if(seen!=available)return false;
 }
 return true;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);for(int i=0;i<5;i++)LP[i]=RP[i]=i+n-5;
 setup();
 vector<pair<int,int>> E((5*n-10)/2);set<Mat> seen;
 while(cin>>E[0].first){
  cin>>E[0].second;for(int i=1;i<(int)E.size();i++)cin>>E[i].first>>E[i].second;
  if(!connclose(n,E))continue;
  Mat m=make(E);
  if(!seen.insert(m).second)continue;
  cout<<n;
  for(auto [a,b]:E)cout<<" "<<a<<" "<<b;
  for(auto row:m)for(int x:row)cout<<" "<<x;
  cout<<endl;
 }
}
