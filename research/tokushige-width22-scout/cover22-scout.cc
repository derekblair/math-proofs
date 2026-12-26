#include <bits/stdc++.h>
using namespace std;
using H=array<int,3>;using K=array<H,3>;
constexpr int KCount=15, Pair=225, A=225*225, Phase=A*225;
int mod(int a){return (a%3+3)%3;}
H spin(const H&v,int s){return {v[mod(s)],v[mod(1+s)],v[mod(2+s)]};}
H can(const H&v){return min(v,min(spin(v,1),spin(v,2)));}
struct Rule{string w;array<int,Pair>D{};vector<int> key;int b;};
int main(int argc,char**argv){
 assert(argc>=2&&argc<=4);
 const int pivot=stoi(argv[1]);int skip=argc>2?stoi(argv[2]):1;assert(skip>0&&pivot>=0&&pivot<15);
 vector<H>T;map<H,int>tid;{ifstream s("MARGINS22.txt"); H z{};while(s>>z[0]>>z[1]>>z[2]){tid[z]=T.size();T.push_back(z);}}assert(T.size()==15);
 array<int,15> neg{}; for(int k=0;k<15;k++)neg[k]=tid.at({T[k][0],T[k][2],T[k][1]});
 if(pivot>neg[pivot])return 0;
 map<string,map<K,int>> bank;map<string,vector<int>> idx;vector<int>S;
 {ifstream f("WIDTHS22.txt");assert(f);string w;int n;while(f>>w>>n){ifstream x("KEYS22-no11-"+w+".txt");assert(x);for(int j=0;j<n;j++){K k{};for(auto&z:k)for(auto&i:z)assert(x>>i);int p=S.size();assert(bank[w].emplace(k,p).second);idx[w].push_back(p);S.push_back(0);}}}
 assert(S.size()==27300);
 {ifstream f("PRIOR22.txt");assert(f);string w;int i,v;while(f>>w>>i>>v){const int j=idx.at(w).at(i);assert(v==1||v==2);S[j]=max(S[j],v);}}
 if(argc==4){ifstream f(argv[3]);assert(f);int i;while(f>>i){assert(0<=i&&i<int(S.size()));S[i]=max(S[i],1);}}
 array<vector<Rule>,15> rules;
 for(int a=0;a<15;a++)for(int sg=0;sg<2;sg++){
  int k=sg?neg[a]:a;H u=T[k];sort(u.begin(),u.end(),greater<int>());int p=u[0],q=u[1],r=u[2];
  for(int h=0;h<3;h++)if(spin(T[k],h)==H{r,p,q}){
   Rule R;R.w=to_string(p)+"x"+to_string(q);
   vector<H> vals;map<H,int> id;
   for(int i=0;i<15;i++)for(int j=0;j<15;j++){
    H G=spin(T[sg?neg[i]:i],-h),J=T[sg?neg[j]:j];
    int d=G[0]-J[0], e=G[1]-J[1],m=q-p;
    assert((m+e-d)%3==0);int u=(m+e-d)/3;H z=can({u+d,u,u-e});
    if(!id.count(z)){id[z]=vals.size();vals.push_back(z);}R.D[i*15+j]=id[z];
   }
   R.b=vals.size();int b=R.b;R.key.resize(b*b*b);
   for(int i=0;i<b;i++)for(int j=0;j<b;j++)for(int q=0;q<b;q++){
    K x{vals[i],vals[j],vals[q]};sort(x.begin(),x.end());R.key[(i*b+j)*b+q]=bank.at(R.w).at(x);
   }
   rules[a].push_back(move(R));
  }
 }
 array<vector<unsigned char>,15> tab;
 array<int,Pair> rev{};for(int j=0;j<Pair;j++)rev[j]=(j%15)*15+j/15;
 for(int k=0;k<15;k++){
  auto& z=tab[k];z.resize(Phase);
  auto build=[&](int i,const Rule& r,bool flip){
   vector<unsigned char> c(r.key.size());transform(r.key.begin(),r.key.end(),c.begin(),[&](int q){return S[q];});
   array<int,Pair>D{};for(int i=0;i<Pair;i++)D[i]=r.D[flip?rev[i]:i];
   for(int u=0;u<Pair;u++)for(int v=0;v<Pair;v++){
    const auto a=(D[u]*r.b+D[v])*r.b;unsigned char* end=z.data()+u*A+v*Pair;
    for(int w=0;w<Pair;w++)end[w]=max(end[w],c[a+D[w]]);
   }
  };
  for(auto&r:rules[k])build(k,r,false);
  for(auto&r:rules[neg[k]])build(k,r,true);
 }
 array<array<int,5>,5>M{};
 auto set=[&](int i,int j,int x){M[i][j]=x;M[j][i]=neg[x];};
 auto coords=[&](int e,int a){array<int,3> z{};int m=0;for(int j=0;j<5;j++)if(j!=e&&j!=a)z[m++]=M[a][j]*15+M[e][j];return z;};
 auto get=[&](int e,int a){auto c=coords(e,a);return tab[M[e][a]][c[0]*A+c[1]*Pair+c[2]];};
 vector<int> yes,pairs;
 for(int i=0;i<15;i++)if(min(i,neg[i])>=pivot)yes.push_back(i);
 for(int a:yes)for(int b:yes)pairs.push_back(a*15+b);
 set(0,1,pivot);
 uint64_t count[3]{}, scanned=0,ord=0;
 auto miss=[&](){
  // Emit every uncovered terminal near closure.
  vector<int> z;
  for(int e=0;e<5;e++)for(int a=0;a<5;a++)if(a!=e){
   const auto c=coords(e,a);for(const Rule&r:rules[M[e][a]])z.push_back(r.key[(r.D[c[0]]*r.b+r.D[c[1]])*r.b+r.D[c[2]]]);
  }
  sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());assert(!z.empty());cout<<"MISS "<<pivot<<" "<<count[0];for(int q:z)cout<<" "<<q;cout<<"\n";
 };
 auto put=[&](int j,int z){set(1,j,z/15);set(0,j,z%15);};
 uint64_t pow2=yes.size()*yes.size(),pow3=pow2*yes.size();
 for(int i:pairs)for(int j:pairs)if(j>=i)for(int k:pairs)if(k>=j){
  if((ord++)%skip)continue;
  scanned++;
  int hi0=tab[pivot][i*A+j*Pair+k];
  if(hi0){count[hi0]+=pow3;continue;}
  put(2,i);put(3,j);put(4,k);
  for(int x:yes)for(int y:yes){
   set(2,3,x);set(2,4,y);
   int b=max(get(0,2),get(1,2));
   if(b){count[b]+=yes.size();continue;}
   for(int z:yes){
    set(3,4,z);
    int hi=max({get(0,3),get(0,4),get(1,3),get(1,4),get(2,3),get(2,4),get(3,4)});
    count[hi]++;if(!hi)miss();
   }
  }
 }
 assert(count[0]+count[1]+count[2]==scanned*pow3);
 cout<<"PIVOT "<<pivot<<" pending "<<count[0]<<" reusable "<<count[1]<<" literal "<<count[2]<<" total "<<scanned*pow3<<" partials "<<scanned<<" skip "<<skip<<"\n";
}
