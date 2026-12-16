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
 if(argc!=3)return 2;init();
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
 uint64_t As=0,eligible=0,Ab=0,four=0,joins=0;
 bool found=false;
 for(int a=0;a<N;a++){
  if(tr(X[a],pl[s2])<X[a])continue;
  ++As;if(c[a].empty()||d[a].empty()){cout<<"row "<<a<<" "<<X[a].size()<<" 0 0 0 0\n";continue;}
  ++eligible;fill(x2.begin(),x2.end(),0);fill(x3.begin(),x3.end(),0);touch.clear();
  for(int u:c[a])for(int b:B[u]){++joins;if(!x2[b]++)touch.push_back(b);}
  for(int v:d[a])for(int b:D[v]){++joins;++x3[b];}
  uint64_t aq=0,ab=0;
  for(int b:touch){
   if(!x3[b])continue;
   ++Ab;++ab;aq+=uint64_t(x2[b])*x3[b];
   if(!found){
    int u=-1,v=-1;
    for(int q:c[a])if(find(B[q].begin(),B[q].end(),b)!=B[q].end()){u=q;break;}
    for(int q:d[a])if(find(D[q].begin(),D[q].end(),b)!=D[q].end()){v=q;break;}
    cout<<"first projected quartet "<<a<<" "<<b<<" "<<u<<" "<<v<<endl;found=true;
   }
  }
  four+=aq;
  cout<<"row "<<a<<" "<<X[a].size()<<" "<<c[a].size()<<" "<<d[a].size()<<" "<<ab<<" "<<aq<<"\n";
 }
 cout<<"normalized isolated-first "<<As<<" support-compatible "<<eligible<<" bad-row A/B pairs "<<Ab<<" sparse joins "<<joins<<" quartets "<<four<<endl;
}
