#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
vector<Part> exact4;
vector<vector<int>> members;
uint16_t fiber4[6][9011],maskpair[15][16];
int both[] = {1,2,4,8,16,31};
int sharedPair(int s,int t){
 int u=insert(s,t),k=0;
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
  if(u==((1<<i)|(1<<j)))return k;++k;
 }
 abort();
}
void init4fib(){
 int lt[4]{0,2,1,3},rt[4]{0,3,1,2};
 for(int a=1;a<16;a++)for(int b=1;b<16;b++){
  int w=0;for(int u=0;u<4;u++)if(a>>u&1)for(int v=0;v<4;v++)if(b>>v&1)w|=1<<(lt[u]^rt[v]);
  if(w==15)maskpair[0][a]|=1<<b;
 }
 int k=0;
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
  for(int z=0;z<exact4.size();z++){
   unsigned f[16]{};
   for(U rows=exact4[z].f;rows;rows&=rows-1){
    int r=countr_zero(rows),a[4]{r&3,(r>>2)&3,(r>>4)&3,0};a[3]=1^a[0]^a[1]^a[2];
    int q=0,l=0;for(int h=0;h<4;h++)if(h!=i&&h!=j)q|=a[h]<<(2*l++);
    f[q]|=1<<a[i];
   }
   for(int u:f)if(u)fiber4[k][z]|=1<<u;
  }
  ++k;
 }
}
bool isFullShared4(int s,int t,int ix,int jx){
 if(popcount(unsigned(s&t))!=2)return false;
 auto A=fiber4[sharedPair(s,s&t)][ix],B=fiber4[sharedPair(t,s&t)][jx];
 for(unsigned x=A;x;x&=x-1)if(B&~maskpair[0][countr_zero(x)])return false;
 return true;
}
vector<int> indices(int n,int index){
 if(n==4)return members[index];
 return {index};
}
Part const& actual(int n,int q){return n==4?exact4[q]:P[n][q];}
vector<End> expand(Shape p,int index){
 auto [s,t]=p;
 int a=popcount(unsigned(s)),b=popcount(unsigned(t));
 int nB=P[b].size();
 auto I=indices(a,index/nB),J=indices(b,index%nB);
 int x[64],y[64];
 for(int z=0;z< (1<<(2*a-2));z++)x[z]=packed(s,z,true);
 for(int z=0;z< (1<<(2*b-2));z++)y[z]=packed(t,z,false);
 vector<End>E;
 for(int i:I)for(int j:J){
  auto const&u=actual(a,i),&v=actual(b,j);
  if(a==4&&b==4&&isFullShared4(s,t,i,j))continue;
  End e;e.u=u.f;e.v=v.f;
  for(int m=1;m<32;m++)e.c[m]=product[u.c[insert(s,m)]][v.c[insert(t,m)]];
  for(U r=u.f;r;r&=r-1){
   int w=x[countr_zero(r)];
   for(U k=v.f;k;k&=k-1){
    int q=w^y[countr_zero(k)],z=flip6(q);
    e.f[q>>6]|=1ull<<(q&63);e.f[z>>6]|=1ull<<(z&63);
   }
  }
  E.push_back(move(e));
 }
 return E;
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 exact4=P[4];lower();members.resize(P[4].size());
 for(int i=0;i<exact4.size();i++){
  auto a=exact4[i];
  auto it=find_if(P[4].rbegin(),P[4].rend(),[&](auto const&x){return !(x.f&~a.f);});
  if(it==P[4].rend())return 4;
  members[P[4].rend()-it-1].push_back(i);
 }
 init4fib();
 if(argc==4&&string(argv[3])=="fibre"){
  uint64_t total=0;
  for(int i=0;i<exact4.size();i++)for(int j=0;j<exact4.size();j++){
   if(!isFullShared4(15,51,i,j))continue;
   ++total;
   if((i*5479+j*1129)%24107==0)cout<<hex<<exact4[i].f<<" "<<exact4[j].f<<endl;
  }
  cerr<<"short full shared-fibre product count "<<total<<endl;
  return 0;
 }
 vector<Perm>all;Perm p{0,1,2,3,4,5};do{all.push_back(p);}while(next_permutation(p.begin(),p.end()));
 array<Shape,4> shape{Shape{3,60},{7,56},{7,57},{15,51}};
 ofstream out(argv[2]);uint64_t total=0,fails=0;
 for(int x=0;x<4;x++){
  if(argc==4&&atoi(argv[3])!=x)continue;
  auto a=shape[x];vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
  auto left=overlapEnds(a.first,a.second);auto L=groups(left);
  set<Shape> reps;for(auto const&p:all){auto b=rel(shape[3],p),g=b;
   for(auto const&q:aut)g=min(g,rel(b,q));reps.insert(g);}
  for(auto b:reps){
   auto right=overlapEnds(b.first,b.second);auto R=groups(right);
   vector<pair<int,int>> cand;
   for(auto const&[c,I]:L)for(auto const&[d,J]:R){
    bool ok1=true;for(int r=0;r<6;r++)if(!ok[c[r]][d[r]]){ok1=false;break;}
    if(!ok1)continue;
    for(int i:I)for(int j:J){
     auto const&u=left[i],&v=right[j];
     if(match(u,v))continue;
     bool all=true;for(int m=1;m<32;m++)if(!ok[u.c[m]][v.c[m]]){all=false;break;}
     if(all)cand.emplace_back(i,j);
    }
   }
   sort(cand.begin(),cand.end(),[](const auto&a,const auto&b){return pair{a.second,a.first}<pair{b.second,b.first};});
   uint64_t raw=0,gate=0,disj=0,pass=0,cachesize=0;
   int jlast=-1;vector<End>Ractual;unordered_map<int,vector<End>>Lcached;
   for(auto [i,j]:cand){
    if(j!=jlast){jlast=j;Ractual=expand(b,j);}
    if(Ractual.empty())continue;
    auto it=Lcached.find(i);
    if(it==Lcached.end()){
     if(cachesize>180000){Lcached.clear();cachesize=0;}
     auto v=expand(a,i);cachesize+=v.size();
     it=Lcached.emplace(i,move(v)).first;
    }
    for(auto const&x:it->second)for(auto const&y:Ractual){
     ++raw;bool cut=true;for(int m:both)if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
     if(!cut)continue;++gate;
     if(match(x,y))continue;++disj;
     for(int m=1;m<32;m++)if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
     if(!cut)continue;
     if(++pass<=1000)out<<x.u<<" "<<x.v<<" "<<y.u<<" "<<y.v<<" "<<b.first<<" "<<b.second<<endl;
    }
   }
   total+=raw;fails+=pass;
   cerr<<"PAIR "<<x<<" "<<b.first<<" "<<b.second<<" lower "<<cand.size()<<" raw "<<raw<<" gate "<<gate<<" disj "<<disj<<" full "<<pass<<endl;
  }
 }
 cerr<<"DONE raw "<<total<<" full "<<fails<<endl;
}
