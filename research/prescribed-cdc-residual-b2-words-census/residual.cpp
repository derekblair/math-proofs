#define main base_main
#include "base.cpp"
#undef main
#include <bit>
#include <set>
#include <fstream>
#include <vector>
#include <numeric>
#include <cassert>
struct Tree {
 int x; const Tree*a=nullptr,*b=nullptr;
};
vector<int> loads(const Tree& k,int s) {
 if(k.x>=0) return {s<<(2*k.x)};
 set<int> o;
 for(int a=1;a<=3;a++)if(a!=s)
  for(auto x:loads(*k.a,a)) for(auto y:loads(*k.b,s^a))o.insert(x^y);
 return {o.begin(),o.end()};
}
array<vector<int>,4> Q;
T putQ(T const&T0){
 T z{};
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)if(a!=b)for(int d:Q[a^b]){
  for(int i=0;i<16;i++)z[b][i^(d>>6)]|=sw(T0[a][i],d&63);
 }
 return z;
}
int kind,qs;
string cur;
set<string> survivors;
uint64_t entered[24]{},partial[24]{},passed[24]{},failed[24]{};
vector<array<int,6>> sym;
int bit(int i){return 1<<i;}
bool okMono(int off,int x) {
 int n=cur.size();
 if(n-off>=2&&cur[n-1]-'0'==x&&cur[n-2]-'0'==x)return false;
 int F[6],L[6];fill_n(F,6,-1);fill_n(L,6,-1);
 for(int i=off;i<n;i++){int y=cur[i]-'0';if(F[y]==-1)F[y]=i;L[y]=i;}
 if(F[x]==-1)return true;
 for(int y=0;y<6;y++)if(x!=y&&F[y]!=-1&&L[y]>=max(F[x],F[y])+2)return false;
 return true;
}
string canon(string s){
 string c=s;
 for(int flip=0;flip<2;flip++,reverse(s.begin(),s.end()))for(auto const&P:sym){
  string t=s;int r=qs;
  int seen[6];fill_n(seen,6,-1);
  for(char &x:t)if(x!='6'){
   int z=x-'0';if(z<qs)x='0'+P[z];else{
    if(seen[z]==-1)seen[z]=r++;
    x='0'+seen[z];
   }
  }
  c=min(c,t);
 }
 return c;
}
void rec(T const&t,int next,int left,int right,int at) {
 int n=cur.size();
 if(at>=0){
  ++entered[n];
  assert(n<=17);
  if(full(t,6)){++passed[n];return;}
  ++failed[n];survivors.insert(canon(cur));
 }else{
  ++partial[n];
  if(full(t,6))return;
  cur+='6';rec(putQ(t),next,left,0,n);cur.pop_back();
 }
 for(int x=0;x<=min(next,5);x++){
  if(!okMono(at+1,x))continue;
  if(at<0){
   int m=left|bit(x);
   if(popcount(unsigned(m&((1<<qs)-1)))>1)continue;
   cur+='0'+x;rec(nxt(t,x),next+(x==next),m,0,-1);cur.pop_back();
  }else{
   int r=right|bit(x),ml=left&((1<<qs)-1),mr=r&((1<<qs)-1);
   if(popcount(unsigned(left&r))>1||popcount(unsigned(mr))>1)continue;
   if(kind<4 && popcount(unsigned(ml|mr))>1)continue;
   if(kind==4 && ml&&mr&&ml!=mr&&countr_zero(unsigned(ml))/2==countr_zero(unsigned(mr))/2)continue;
   cur+='0'+x;rec(nxt(t,x),next+(x==next),left,r,at);cur.pop_back();
  }
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 kind=stoi(argv[1]);qs=kind;assert(qs>=2&&qs<=4);
 Tree l0{0},l1{1},l2{2},l3{3},a{-1,&l0,&l1},b{-1,&l2,&l3},c{-1,&a,kind==3?&l2:&b};
 auto&t=kind==2?a:c;
 for(int i=1;i<=3;i++)Q[i]=loads(t,i);
 array<int,6> p{};iota(p.begin(),p.end(),0);
 do{
  if(kind==3&&p[2]!=2)continue;
  if(kind==4&&p[0]/2!=p[1]/2)continue;
  sym.push_back(p);
 }while(next_permutation(p.begin(),p.begin()+qs));
 T T0{};T0[1][0]=1;rec(T0,qs,0,0,-1);
 size_t m=0;array<int,24> normal{};
 ofstream data("RESIDUAL-"+to_string(kind)+".txt");
 for(auto&w:survivors){++normal[w.size()];m=max(m,w.size());data<<w<<"\n";}
 cout<<"kind "<<kind<<" canonical survivors "<<survivors.size()<<" max "<<m<<"\n";
 for(int i=0;i<24;i++)if(entered[i]||partial[i])
  cout<<i<<" "<<partial[i]<<" "<<entered[i]<<" "<<passed[i]<<" "<<failed[i]<<" "<<normal[i]<<"\n";
}
