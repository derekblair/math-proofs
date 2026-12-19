#include "helpers.cpp"
#include <unordered_map>
int old(int absolute,int omitted){return absolute-(absolute>omitted);}
int oldToPhysical(int k,int omitted){return k+(k>=omitted);}
int idx(array<int,5> p){
 for(int r=0;r<120;r++){
  bool same=true;for(int j=0;j<5;j++)same&= pm[r][1<<j]==1<<p[j];
  if(same)return r;
 }
 abort();
}
using Lists=vector<vector<int>>;
int main(int argc,char**argv){
 if(argc!=5)return 2;init();
 vector<F> X;F f;ifstream in(argv[1]);unordered_map<F,int,Hash> ids;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){ids.emplace(f,X.size());X.push_back(f);}
 if(X.size()!=17595)return 3;
 const int N=X.size();Lists all(N),hard(N);
 vector<array<int,24>> orbit(N);
 vector<int> q;for(int r=0;r<120;r++)if(pm[r][1]==1)q.push_back(r);
 if(q.size()!=24)return 4;
 for(int k=0;k<N;k++)for(int r=0;r<24;r++)orbit[k][r]=ids.at(tr(X[k],pl[q[r]]));
 ifstream row(argv[2]);int x,y,h;uint64_t n=0;
 while(row>>x>>y>>h){
  if(x<0||x>=N||y<0||y>=N)return 5;++n;
  for(int r=0;r<24;r++){
   int a=orbit[x][r],b=orbit[y][r];all[a].push_back(b);
   if(h)hard[a].push_back(b);
  }
 }
 if(n!=753039)return 6;
 auto clean=[](Lists& A){uint64_t n=0;for(auto &v:A){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());n+=v.size();}return n;};
 cerr<<"literal bad edges "<<clean(all)<<" bad+affine-isolation "<<clean(hard)<<endl;
 auto place=[&](int a,int b,Lists const& in,bool transpose){
  array<int,6>p; p[0]=a;p[1]=b;
  int t=2;for(int j=0;j<6;j++)if(j!=a&&j!=b)p[t++]=j;
  array<int,5>u,v;for(int i=0;i<5;i++){
   u[i]=old(p[oldToPhysical(i,0)],a);v[i]=old(p[oldToPhysical(i,1)],b);
  }
  int l=idx(u),r=idx(v);vector<int>L(N),R(N);
  for(int i=0;i<N;i++){L[i]=ids.at(tr(X[i],pl[l]));R[i]=ids.at(tr(X[i],pl[r]));}
  Lists out(N);
  for(int i=0;i<N;i++)for(int j:in[i]){
   if(!transpose)out[L[i]].push_back(R[j]);else out[R[j]].push_back(L[i]);
  }
  return out;
 };
 Lists c=place(0,2,hard,false),d=place(0,3,hard,false),B=place(1,2,all,true),D=place(1,3,all,true);
 int s2=idx({0,1,2,4,3});
 vector<int>x2(N),x3(N),touch;
 int a=atoi(argv[3]);if(a<0||a>=N)return 7;
 for(int u:c[a])for(int b:B[u])x2[b]++;
 for(int v:d[a])for(int b:D[v])x3[b]++;
 ofstream sh(argv[4]);
 sh<<a<<"\n";
 size_t b=0;
 for(int j=0;j<N;j++)if(x2[j]&&x3[j]){++b;sh<<j<<" ";}sh<<"\n";
 for(int u:c[a])sh<<u<<" ";sh<<"\n";
 for(int v:d[a])sh<<v<<" ";sh<<"\n";
 cout<<"isolated A="<<a<<" old size="<<X[a].size()<<"; roles "<<b<<" "<<c[a].size()<<" "<<d[a].size()<<endl;
}
