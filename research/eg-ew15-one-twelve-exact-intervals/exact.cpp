#include <bits/stdc++.h>
using namespace std;
using A=array<int,5>;
vector<pair<int,int>> ops={{1,4},{2,3},{3,4}};
int root(array<int,52>&d,int x){while(x!=d[x])x=d[x];return x;}
using F=array<vector<int>,5>;
struct Rim {array<int,15> v; };
int good(F& f,A & sizes, array<uint64_t,52>& g,bool span6,set<array<int,11>>& signatures){
 // For each face, list all allowed assignments of its contiguous rim intersection.
 array<vector<Rim>,5> rows;
 array<pair<int,int>,5> req={{{0,2},{0,1},{1,2},{0,0},{2,2}}};
 for(int k=0;k<5;k++) {
  int n=sizes[k];
  for(int d=1;d<=n/2;d++){
   if(span6&&n==12&&d!=6)continue;
   if(n%2&&n-2*d==1)continue;
   for(int l=req[k].second-d;l<=req[k].first;l++){
    int r=l+d;if(l< -6||r>8)continue;
    if(k==3&&r!=0)continue;
    if(k==4&&l!=2)continue;
    for(int p=0;p<n;p++)for(int s:{-1,1}) {
     Rim a; a.v.fill(-1);
     bool b=true;
     for(int i=l;i<=r;i++){
      int v=f[k][(p+s*(i-l)+n)%n];
      if((i>=0&&i<=2&&v!=i)||(v<3&&v!=i)){b=false;break;}
      a.v[i+6]=v;
     }
     if(b)rows[k].push_back(a);
    }
   }
  }
 }
 array<Rim,5> selected;
 int modes=0;
 auto extend=[&](auto&& self,int k,Rim &b)->bool {
  if(k==5){
   for(int k=0;k<5;k++)for(int i=0;i<15;i++)if(b.v[i]>=0&&selected[k].v[i]<0&&find(f[k].begin(),f[k].end(),b.v[i])!=f[k].end())return false;
   uint64_t rim=0;
   for(int x:b.v)if(x>=0)rim|=1ull<<x;
   int allowed[]={0,0,0,8,6,38,90,188};
   auto dfs=[&](auto&& rec,int i,int x,uint64_t seen,int j)->bool{
    uint64_t nei=g[x]&~seen;
    while(nei){int y=__builtin_ctzll(nei);nei&=nei-1;
     if(rim>>y&1){
      int z=find(b.v.begin(),b.v.end(),y)-b.v.begin();
      if(z<=i)continue;
      int d=min(z-i,15-(z-i));
      if(j==1&&d==1)continue;
      if(!(allowed[j]>>d&1))return false;
     } else if(j<7&&!rec(rec,i,y,seen|(1ull<<y),j+1))return false;
    }
    return true;
   };
   for(int i=0;i<15;i++)if(b.v[i]>=0&&!dfs(dfs,i,b.v[i],(1ull<<b.v[i]),1))return false;
   int mode=(b.v[5]==4?1:0)|(b.v[9]==3?2:0);
   modes|=1<<mode;
   array<int,11> R{};R[0]=mode;
   for(int j=0;j<5;j++){
    auto &v=selected[j].v;
    int l=0;while(v[l]<0)l++;
    int r=14;while(v[r]<0)r--;
    R[2*j+1]=l-6;R[2*j+2]=r-6;
   }
   signatures.insert(R);
   return false;
  }
  for(auto& a:rows[k]){
   Rim c=b; bool ok=true;
   for(int i=0;i<15;i++)if(a.v[i]>=0){
    if(c.v[i]>=0&&c.v[i]!=a.v[i]){ok=false;break;}
    if(c.v[i]<0&&find(c.v.begin(),c.v.end(),a.v[i])!=c.v.end()){ok=false;break;}
    c.v[i]=a.v[i];
   }
   if(!ok)continue;
   // Existing and new faces must each contain precisely their assigned rim vertices.
   for(int i=0;i<15;i++)if(c.v[i]>=0&&a.v[i]<0&&find(f[k].begin(),f[k].end(),c.v[i])!=f[k].end())ok=false;
   if(!ok)continue;
   selected[k]=a;
   if(self(self,k+1,c))return true;
  }
  return false;
 };
 // Global assignments must check each earlier face too: use a separate leaf row restriction.
 Rim a; a.v.fill(-1);extend(extend,0,a);return modes;
}
bool dyadic(array<uint64_t,52>&g){
 auto dfs=[&](auto&&rec,int a,int x,uint64_t seen,int j)->bool{
  if((j==4||j==8||j==16||j==32)&&(g[x]>>a&1))return true;
  if(j==32)return false;
  uint64_t nei=g[x]&~seen&(~0ull<<(a+1));
  while(nei){int y=__builtin_ctzll(nei);nei&=nei-1;if(rec(rec,a,y,seen|(1ull<<y),j+1))return true;}
  return false;
 };
 for(int a=0;a<52;a++)if(dfs(dfs,a,a,1ull<<a,1))return true;
 return false;
}
int main(int argc,char**argv){
 int shard=argc>1?atoi(argv[1]):0, mod=argc>2?atoi(argv[2]):1, row=0;
 string audit=argc>3?argv[3]:"";bool span6=argc>4&&string(argv[4])=="span6";
 auto code=[](int v)->char{return v==12?'Z':(v==11?'Y':(v==10?'X':char('0'+v)));};
 for(int n:{6,7,9,10,11,12})for(int m:{5,6,7,9,10,11,12})for(int o:{5,6,7,9,10,11,12})for(int t:{5,6,7,9,10,11,12})for(int u:{5,6,7,9,10,11,12}){
  A sizes={n,m,o,t,u};
  string name;for(int v:sizes)name.push_back(code(v));
  if(audit.empty()){
  if(count(sizes.begin(),sizes.end(),12)!=1)continue;
  bool forbidden=false;
  for(auto [x,y]:array<pair<int,int>,7>{{{0,1},{0,2},{1,2},{0,3},{1,3},{0,4},{2,4}}}){
   int z=sizes[x]+sizes[y]-2;
   forbidden|=(z==4||z==8||z==16||z==32);
  }
  if(forbidden)continue;
  } else if(audit!=name)continue;
  if(row++%mod!=shard)continue;
  int next=8;
  F f={{{0,1,2,3},{1,0,5},{2,1,6},{0,4},{2,7}}};
  int end[]={4,6,7,5,3};
  
  for(int i=0;i<5;i++){
   while(int(f[i].size())+1<sizes[i])f[i].push_back(next++);
   f[i].push_back(end[i]);
  }
  int valid=0,notarget=0,survive=0,modes=0;
  set<array<int,11>> signatures;
  for(int p=-1;p<m*u;p++)for(int q=-1;q<o*t;q++)for(int r=-1;r<t*u;r++){
   array<int,52>d; iota(d.begin(),d.end(),0);
   auto join=[&](int a,int b,int e){
    if(e<0)return;
    int i=e/sizes[b],j=e%sizes[b];
    for(int x:{0,1}){
     int v=root(d,f[a][(i+x)%sizes[a]]),w=root(d,f[b][(j+1-x)%sizes[b]]);
     if(v!=w)d[max(v,w)]=min(v,w);
    }
   };
   join(1,4,p);join(2,3,q);join(3,4,r);
   F z=f;
   array<uint64_t,5> sets{};
   array<uint64_t,52> g{};
   auto eg=[&](int i,int a,int b){
    for(int j=0;j<sizes[i];j++){int x=z[i][j],y=z[i][(j+1)%sizes[i]];if((x==a&&y==b)||(x==b&&y==a))return true;}
    return false;
   };
   bool ok=true;
   for(int i=0;i<5;i++){
    for(int&v:z[i]){v=root(d,v);sets[i]|=1ull<<v;}
    if(__builtin_popcountll(sets[i])!=sizes[i]){ok=false;break;}
    for(int j=0;j<sizes[i];j++){
     int x=z[i][j],y=z[i][(j+1)%sizes[i]];
     g[x]|=1ull<<y;g[y]|=1ull<<x;
    }
   }
   if(!ok)continue;
   for(int i=0;i<next;i++)if(__builtin_popcountll(g[i])>3)ok=false;
   if(!ok)continue;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
    uint64_t d=sets[i]&sets[j];
    bool want=!((i==1&&j==4&&p<0)||(i==2&&j==3&&q<0)||(i==3&&j==4&&r<0));
    if(!want){if(d)ok=false;continue;}
    if(__builtin_popcountll(d)!=2){ok=false;continue;}
    int a=__builtin_ctzll(d),b=__builtin_ctzll(d&(d-1));
    if(!eg(i,a,b)||!eg(j,a,b))ok=false;
   }
   if(!ok)continue;
   valid++;
   if(dyadic(g))continue;
   notarget++;
   if(int a=good(z,sizes,g,span6,signatures)){
     survive++;modes|=a;
     if(sizes==A{7,7,7,7,7}){
      assert(p<0&&q<0);
      if(r>=0)assert(z[3][3]==z[4][4]&&z[3][2]==z[4][5]);
      // For alternating rim contacts, the two interiors of all five Q paths.
      vector<pair<int,int>> qi={{z[3][3],z[3][2]}, {z[1][4],z[1][5]},
       {z[0][5],z[0][4]}, {z[2][3],z[2][4]}, {z[4][5],z[4][4]}};
      int collisions=0;
      for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int x:{qi[i].first,qi[i].second})for(int y:{qi[j].first,qi[j].second})if(x==y)collisions++;
      assert(collisions==(r<0?0:2));
     }
   }
  }
  cout<<name;
  cout<<" "<<valid<<" "<<notarget<<" "<<survive<<" "<<modes<<"\n";
  for(const auto &R:signatures){cout<<"SIG "<<name;for(int v:R)cout<<" "<<v;cout<<"\n";}
  cout<<flush;
 }
}
