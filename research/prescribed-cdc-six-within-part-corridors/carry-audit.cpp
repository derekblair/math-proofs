#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;
using Perm=array<int,4>;using St=tuple<U,int,int>;
const Perm I{0,1,2,3},L{0,2,1,3},R{0,3,1,2},T{0,1,3,2};
int n,k;vector<Perm>P;
int code(const Perm&p){return find(P.begin(),P.end(),p)-P.begin();}
int pal(const Perm&p,int q){
 int x=0;for(int j=0;j<k-1;j++)x|=p[q>>(2*j)&3]<<(2*j);return x;
}
int compose(int a,int b){
 auto g=P.at(a/n),h=P.at(b/n);Perm z{};
 for(int j=0;j<4;j++)z[j]=g[h[j]];
 return code(z)*n+((a%n)^pal(g,b%n));
}
vector<int> points(U z){vector<int>w;for(int i=0;i<6*n;i++)if((z>>i)&1)w.push_back(i);return w;}
vector<pair<int,int>> pairs(){
 vector<pair<int,int>> H;
 for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){
  int d=(a?1<<(2*(a-1)):0)^(1<<(2*(b-1)));
  H.emplace_back(d,2*d);
 }return H;
}
bool rich(U g,const vector<pair<int,int>>&H){
 auto w=points(g);
 for(auto [a,b]:H){
  bool invariant=true;
  for(int i:w)if(!(g>>(i^a)&1)||!(g>>(i^b)&1)){invariant=false;break;}
  if(invariant)return true;
 }return false;
}
vector<U> arms(const vector<pair<int,int>>&H){
 set<U> S;vector<U> q;
 auto add=[&](U z){if(S.insert(z).second)q.push_back(z);};
 add(1);for(int i=0;i<k-1;i++)add(U(1)<<(1<<(2*i)));
 for(int i=0;i<q.size();i++)for(int j=0;j<=i;j++){
  U z=0;
  for(int a:points(q[i]))for(int b:points(q[j])){
   z|=U(1)<<(pal(L,a)^pal(R,b));z|=U(1)<<(pal(R,a)^pal(L,b));
  }
  if(!rich(z,H))add(z);
 }
 return q;
}
void run(int x){
 k=x;n=1<<(2*k-2);
 vector<vector<int>> table(6*n,vector<int>(6*n));
 for(int i=0;i<6*n;i++)for(int j=0;j<6*n;j++)table[i][j]=compose(i,j);
 auto H=pairs();auto q=arms(H);
 assert(q.size()==(k==2?5:70));
 vector<vector<int>> ops;
 vector<bool> mono;
 for(auto a:q){
  auto possibilities=points(a);vector<int> moves;
  for(int c:possibilities){
   moves.push_back(code(L)*n+pal(R,c));moves.push_back(code(R)*n+pal(L,c));
  }
  ops.push_back(moves);mono.push_back(possibilities.size()==1);
 }
 set<St> S{{(U(1)<<(code(I)*n))|(U(1)<<(code(T)*n)),-1,0}};
 vector<int> counts{1};
 for(int j=0;j<10&&S.size();j++){
  set<St> results;
  for(auto [X,l,r]:S){
   auto pp=points(X);
   for(int i=0;i<q.size();i++){
    const int h=mono[i]?(l==i?r+1:1):0;if(h>=3)continue;
    U y=0;for(int a:ops[i])for(int b:pp)y|=U(1)<<table[a][b];
    if(rich(y,H)||(!mono[i]&&X==y))continue;
    results.emplace(y,h?i:-1,h);
   }
  }
  S=std::move(results);counts.push_back(S.size());
 }
 auto expected=k==2?vector<int>{1,5,17,19,10,4,0}:vector<int>{1,70,550,1279,1434,1203,697,349,126,45,0};
 assert(counts==expected);
 cout<<"independent affine-comp audit for "<<k<<" labels: ";
 for(auto n:counts)cout<<n<<" ";cout<<"\n";
}
int main(){Perm p=I;do P.push_back(p);while(next_permutation(p.begin()+1,p.end()));run(2);run(3);}
