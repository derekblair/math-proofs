#include <bits/stdc++.h>
using namespace std;
constexpr int W=80;
using B=bitset<W>;
using A=vector<array<int,3>>;
vector<vector<int>> faces(const A &a){
 int n=a.size();
 bool used[W][W]{};
 vector<vector<int>> F;
 for(int i=0;i<n;i++)for(const int j:a[i])if(!used[i][j]){
  int x=i,y=j; vector<int> w;
  do{
   assert(!used[x][y]);used[x][y]=true;w.push_back(x);
   const auto &p=a[y];int k=find(p.begin(),p.end(),x)-p.begin();
   assert(k<3);x=y;y=p[(k+1)%3];
  }while(x!=i||y!=j);
  assert(w.size()==5||w.size()==6);
  F.push_back(w);
 }
 return F;
}
B patch(const vector<vector<int>>&F,const vector<int>&P,int length){
 int count[W*W]{};vector<int> live;
 for(int j:P){auto &p=F[j];int k=p.size();
  for(int a=0;a<k;a++){int x=p[a],y=p[(a+1)%k];if(x>y)swap(x,y);int z=W*x+y;if(!count[z]++)live.push_back(z);}
 }
 vector<int> d[W];B T;int e=0;
 for(int z:live)if(count[z]==1){int x=z/W,y=z%W;d[x].push_back(y);d[y].push_back(x);T[x]=T[y]=1;e++;}
 if(e!=length||int(T.count())!=e)return {};
 int u=-1;
 for(int i=0;i<W;i++)if(T[i]){if(d[i].size()!=2)return {};u=i;}
 int nex=u,pr=-1;B M;
 do{
  M[nex]=1;int x=d[nex][0]==pr?d[nex][1]:d[nex][0];pr=nex;nex=x;
 }while(nex!=u);
 return M==T?T:B{};
}
bool blind(const A &a,int v){
 int n=a.size();
 auto path=[&](auto&& self,int s,int x,B seen,int l)->bool{
  if((l==4||l==8||l==16)&&find(a[x].begin(),a[x].end(),s)!=a[x].end())return true;
  if(l==16)return false;
  for(int y:a[x])if(y>s&&!seen[y]&&y!=v){seen[y]=1;if(self(self,s,y,seen,l+1))return true;seen[y]=0;}
  return false;
 };
 for(int i=0;i<n;i++)if(i!=v){B X;X[i]=1;if(path(path,i,i,X,1))return true;}
 return false;
}
int main(){
 string hdr;for(int j=0;j<15;j++){int x=cin.get();assert(x>=0);hdr.push_back(x);}assert(hdr==">>planar_code<<");
 long long total=0,bad=0,leftover=0,exact=0;map<int,array<long long,3>> hist;
 while(true){
  int n=cin.get();if(n==EOF)break;
  assert(n>=20&&n<=74);
  A a(n);
  for(auto &r:a){for(int &j:r){j=cin.get()-1;assert(j>=0&&j<n);}assert(cin.get()==0);}
  auto F=faces(a);assert(F.size()==n/2+2);int f=F.size(),pents=0;
  vector<vector<int>> L(f);int used[W][W];fill(&used[0][0],&used[0][0]+W*W,-1);
  for(int j=0;j<f;j++){
   auto &p=F[j];pents+=p.size()==5;
   for(int i=0;i<int(p.size());i++){
    int x=p[i],y=p[(i+1)%p.size()];assert(used[x][y]==-1);used[x][y]=j;
   }
  }
  assert(pents==12);
  for(int j=0;j<f;j++){
   auto &p=F[j];
   for(int i=0;i<int(p.size());i++){
    int x=p[i],y=p[(i+1)%p.size()];L[j].push_back(used[y][x]);assert(used[y][x]>=0);
   }
  }
  B cand;for(int i=0;i<n;i++)cand[i]=1;
  for(int j=0;j<f&&cand.any();j++)if(F[j].size()==5)
   for(int k:L[j])if(k>j&&F[k].size()==5){B X=patch(F,{j,k},8);if(X.any())cand&=X;}
  for(int j=0;j<f&&cand.any();j++)if(F[j].size()==6)
   for(int i=0;i<6&&cand.any();i++)for(int k:{(i+3)%6,(i+4)%6}){
    int u=L[j][i],v=L[j][(i+1)%6],w=L[j][k];
    if(F[u].size()==6&&F[v].size()==6&&F[w].size()==6){
     B X=patch(F,{j,u,v,w},16);if(X.any())cand&=X;
    }
   }
  total++;hist[n][0]++;
  if(cand.any()){leftover++;hist[n][1]++;}
  for(int j=0;j<n;j++)if(cand[j]){
   exact++;
   if(!blind(a,j)){bad++;hist[n][2]++;cout<<"residual "<<n<<" "<<total<<" "<<j<<"\n"<<flush;}
  }
 }
 for(auto [n,c]:hist)cout<<n<<" "<<c[0]<<" "<<c[1]<<" "<<c[2]<<"\n";
 cout<<"total "<<total<<" local residual graphs "<<leftover<<" exact deleted tests "<<exact<<" bad "<<bad<<"\n";
}
