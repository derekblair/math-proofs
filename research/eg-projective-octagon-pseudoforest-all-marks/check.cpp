#include <bits/stdc++.h>
using namespace std;
const int n=9,L=(1<<n)-1; // center=0, P1 pair=1,2
int g[n],typ[n],ds[n];
int base[n], known[n][n], degs[]={5,5,6,7,8};
int octSeat=0;
int dp[1<<n],sumd[1<<n],edges[1<<n];
vector<pair<int,int>> chords;array<long long,4> counts{};
bool okpair(int a,int b){
 if(a==4||b==4)return min(a,b)<=1;
 return a||b;
}
int pc(int x){return __builtin_popcount(unsigned(x));}
int idx(int x){return __builtin_ctz(unsigned(x));}
bool addable(int v,int S){
 int M=g[v]&S;
 if(!M||pc(M)>=ds[v])return false;
 if(pc(M)==1)return true;
 int seen=0, todo=M&-M, ec=0;
 for(int W=M;W;W&=W-1){
  int u=idx(W), val=pc(known[v][u]&M);
  if(val>2)return false;ec+=val;
 }
 if(ec!=2*(pc(M)-1))return false;
 while(todo){int u=idx(todo);int b=1<<u;todo^=b;seen|=b;todo|=known[v][u]&M&~seen;}
 return seen==M;
}
bool enough(int d,int m){for(int t:{8,16,32})if(d+m<=t&&t<=d+2*m)return true;return false;}
vector<pair<int,int>> test;
void eval(vector<int> grp,vector<int> free){
 if(free.empty()){
  ++counts[2];
  for(auto [S,d]:test){
   int k=0;for(int M:grp){int x=pc(M&S); k+=x>0&&x<3;}
   if(enough(d,k))return;
  }
  ++counts[3];
  return;
 }
 int x=free.back();free.pop_back();
 bool required=octSeat && (g[x]>>octSeat&1);
 for(int i=1;i<int(grp.size());i++){
  if(octSeat && required!=bool(grp[i]>>octSeat&1))continue;
  if(pc(grp[i])>=3|| (g[x]&grp[i])!=grp[i])continue;
  grp[i]|=1<<x;eval(grp,free);grp[i]^=1<<x;
 }
 if(!required){grp.push_back(1<<x);eval(grp,free);}
}
void full(){
 ++counts[1];
 test.clear();
 dp[0]=sumd[0]=edges[0]=0;
 for(int S=1;S<=L;S++){
  int v=idx(S),T=S&(S-1);
  sumd[S]=sumd[T]+ds[v];
  edges[S]=edges[T]+pc(T&g[v]);
  if(!T)dp[S]=1;
  else{
    dp[S]=0;
    for(int R=S;R;R&=R-1){int u=idx(R);int W=S^(1<<u);
      if(dp[W]&&addable(u,W)){dp[S]=1;break;}
    }
  }
  if(dp[S]){int d=sumd[S]-2*edges[S];if(d<=32)test.push_back({S,d});}
 }
 vector<int> free;for(int u=3;u<n;u++)if(typ[u]==1)free.push_back(u);
 if(octSeat)eval({7,1<<octSeat,1<<octSeat},free);else eval({7},free);
}
void setedge(int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
void deledge(int a,int b){g[a]^=1<<b;g[b]^=1<<a;}
void enumerate(int p,int e){
 if(p==int(chords.size())){full();return;}
 auto [a,b]=chords[p];enumerate(p+1,e);
 if(e<24&&pc(g[a])<ds[a]&&pc(g[b])<ds[b]&&okpair(typ[a],typ[b])){setedge(a,b);enumerate(p+1,e+1);deledge(a,b);}
}
void color(int u){
 if(u<n){
  for(int i=0;i<5;i++){
    if((i==4)!=(u==octSeat))continue;
    if((u==3||u==8)&&i==3)continue;
    if(!okpair(typ[u-1],i)|| (u==8&&!okpair(i,typ[1])))continue;
    typ[u]=i;ds[u]=degs[i];color(u+1);
  }
  return;
 }
 for(int A=0;A<256;A++){
   if(pc(A)>2||(A&((1<<0)|(1<<1)|(1<<7))))continue; // vertices encoded A bit u-1; g1 fixed ring v2,v8
   for(int B=0;B<256;B++){
    if(pc(B)>2||(B&((1<<0)|(1<<1)|(1<<2))))continue; // g2 fixed v1,v3
    copy(base,base+n,g);
    for(int v=3;v<n;v++){if(A>>(v-1)&1)setedge(1,v);if(B>>(v-1)&1)setedge(2,v);}
    bool ok=true;
    for(int v=3;v<n;v++){
      int t=pc(g[v]&6);
      if((v==octSeat&&t)||(typ[v]<2&&t<2)||(typ[v]==2&&t<1)||pc(g[v])>ds[v]){ok=false;break;}
    }
    // Opposite a--b corner needs either a common ring neighbor or an open slot at both.
    if(!(g[1]&g[2]&~7)&& (pc(g[1])==5||pc(g[2])==5))ok=false;
    if(!ok)continue;
    ++counts[0];enumerate(0,16+pc(A)+pc(B));
   }
 }
}
int main(){
 for(int j=1;j<n;j++){
  int k=j==n-1?1:j+1;
  setedge(0,j);setedge(j,k);
  int tri[]={0,j,k};
  for(int a:tri)for(int b:tri)for(int c:tri)if(a!=b&&a!=c&&b!=c)known[a][b]|=1<<c;
 }
 copy(g,g+n,base);
 for(int j=3;j<n;j++)for(int k=j+2;k<n;k++)chords.push_back({j,k});
 typ[1]=typ[2]=1;ds[0]=8;ds[1]=ds[2]=5;
 cout<<"Columns: label/corner rows, full induced rows, mark assignments, survivors\n";
 auto emit=[&](const char* label,array<long long,4> want){
    cout<<label;for(long long c:counts)cout<<" "<<c;cout<<"\n";
    if(counts!=want)exit(1);counts.fill(0);
 };
 octSeat=0;color(3);emit("isolated O1",{3241,773862,775250,0});
 for(octSeat=4;octSeat<=7;octSeat++)color(3);
 emit("one O2 neighbor",{72,572,996,0});
}
