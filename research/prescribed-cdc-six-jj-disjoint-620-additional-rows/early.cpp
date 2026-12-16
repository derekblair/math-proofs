#include "helpers.cpp"
#include <unordered_map>
#include <sstream>
int map0(int omit,int q){int r=0,j=0;for(int i=0;i<6;i++)if(i!=omit){r|=(q>>i&1)<<j;++j;}return r;}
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
 if(argc!=7)return 2;init();initC();initJ();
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
 vector<C> K;ifstream capFile(argv[3]);C k;
 for(int a;capFile>>a;){k.a[0]=a;for(int i=1;i<16;i++){int u;if(!(capFile>>u))abort();k.a[i]=u;}K.push_back(k);}
 if(K.size()!=N)return 7;
 using Caps=array<uint8_t,32>;
 vector<Caps>C0[4];
 for(int i=0;i<4;i++){
  int cuts[32];for(int m=0;m<32;m++)cuts[m]=map0(i,m);
  for(auto const&k:K){
   Caps out{};for(int m=0;m<32;m++)out[m]=get(k,cuts[m]);C0[i].push_back(out);
  }
 }
 int ok2[18][18]{};
 for(int i=1;i<18;i++)for(int j=1;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){ok2[i][j]|=a+c>=4&&b+d>=4;});});
 auto fcap=[&](int i,int a,int b){
  Caps out{};for(int m=1;m<32;m++)out[m]=product[C0[i][a][m]][C0[i+1][b][m]];return out;
 };
 auto ok=[&](Caps const&a,Caps const&b){for(int m=1;m<32;m++)if(!ok2[a[m]][b[m]])return false;return true;};
 ifstream ph(argv[4]);uint64_t floor=stoull(argv[5]),threshold=stoull(argv[6]);string text;
 vector<pair<int,uint64_t>> A;
 while(getline(ph,text)){
  string tag;uint64_t a,b,c,d,e,w;istringstream f(text);
  if(f>>tag>>a>>b>>c>>d>>e>>w && tag=="row" && floor<w && w<=threshold)A.push_back({a,w});
 }
 vector<vector<uint16_t>> ls(N),rs(N);
 for(int i=0;i<N;i++)each(X[i],[&](int q){ls[i].push_back(colJ[0][0][q]);rs[i].push_back(colJ[1][1][q]);});
 uint64_t trials=0;
 uint64_t expected=0,test=0,misses=0,eligibleMisses=0,build=0;
 vector<vector<int>> lefts(N),rights(N);
 for(auto [a,w]:A){
  expected+=w;uint64_t thisA=0;
  for(auto &v:lefts)v.clear();for(auto &v:rights)v.clear();
  for(int x=0;x<c[a].size();x++)for(int b:B[c[a][x]])lefts[b].push_back(x);
  for(int y=0;y<d[a].size();y++)for(int b:D[d[a][y]])rights[b].push_back(y);
  int nC=c[a].size(),nD=d[a].size();
  vector<Wide> ends(nC*nD);vector<uint8_t> filled(nC*nD);
  for(int b=0;b<N;b++){
   if(lefts[b].empty()||rights[b].empty())continue;
   for(int x:lefts[b])for(int y:rights[b]){
    ++test;++thisA;size_t key=x*nD+y;
    if(!filled[key]){
     ends[key]=compileJ(2,3,X[c[a][x]],X[d[a][y]]);filled[key]=1;++build;
    }
    auto const &target=ends[key];
    bool hit=false;
    for(int u:ls[a]){
     for(int v:rs[b]){int w=u^v;++trials;
      if(target[w>>6]>>(w&63)&1){hit=true;break;}
     }
     if(hit)break;
    }
    if(!hit){
     ++misses;
     bool possible=ok(fcap(0,a,b),fcap(2,c[a][x],d[a][y]));
     eligibleMisses+=possible;
     if(misses<=20||possible)cout<<"no exact colour "<<a<<" "<<b<<" "<<c[a][x]<<" "<<d[a][y]<<" upper cap eligible "<<possible<<endl;
    }
   }
  }
  if(thisA!=w)throw runtime_error("zip count mismatch");
  if(test/50000000!=(test-thisA)/50000000)cerr<<"tested "<<test<<", early witness trials "<<trials<<", misses "<<misses<<", cap-eligible misses "<<eligibleMisses<<endl;
 }
 cout<<"disjoint tail additional "<<A.size()<<" row count range ("<<floor<<","<<threshold<<"] "
     <<"exact quartets "<<test<<" expected "<<expected<<" masks disjoint "<<misses
     <<", cap-eligible misses "<<eligibleMisses<<", early witness trials "<<trials
     <<", first-right profiles "<<build<<endl;
 return eligibleMisses!=0;
}
