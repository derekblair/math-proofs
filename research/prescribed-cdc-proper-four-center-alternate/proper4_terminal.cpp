#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using C=array<int,62>;
struct R{U f;string c;};
struct E{vector<int>f;C c;};
vector<R>D[5];int bit(int x){return 1<<x;}int sc(int x){return popcount((unsigned)x);}
vector<int> labels(int m){vector<int>v;for(int i=0;i<6;i++)if(m&bit(i))v.push_back(i);return v;}
int loc(int m,vector<int>const&v){int r=0;for(int j=0;j<v.size();j++)if(m&bit(v[j]))r|=bit(j);return r;}
vector<R const*> filtered(int m,int unique){vector<R const*>o;auto v=labels(m);int w=loc(unique,v);
 for(auto const&r:D[v.size()]){
  bool yes=true;for(int j=w;j;j=(j-1)&w)if(r.c[j]!='4'){yes=false;break;}
  if(yes)o.push_back(&r);
 }return o;
}
vector<E> embed(vector<R const*>const&rows,int s,int ax){
 auto lab=labels(s);int n=lab.size(),all=bit(n)-1;
 int u=ax==1?2:1;int ro[4]={0,ax,u,ax^u};vector<E>out;
 for(auto *r:rows){
  E z;for(int i=1;i<32;i++){int q=loc(i,lab);z.c[2*(i-1)]=r->c[q]-'0';z.c[2*(i-1)+1]=r->c[all^q]-'0';}
  for(U f=r->f;f;f&=f-1){
   int a=countr_zero(f),x=0,last=1;
   for(int j=0;j<n-1;j++){int p=(a>>(2*j))&3;last^=p;x|=ro[p]<<(2*lab[j]);}
   x|=ro[last]<<(2*lab.back());z.f.push_back(x);
  }
  out.push_back(move(z));
 }
 return out;
}
int permu(int s,array<int,3>p){int n=0;for(int j=0;j<3;j++)if(s&bit(j))n|=bit(p[j]);return n;}
vector<array<int,6>>patterns;
void pat(array<int,6>&v,int n,int lo){
 if(n==6){
  array<int,3>p{0,1,2};do{array<int,6>r;for(int j=0;j<6;j++)r[j]=permu(v[j],p);sort(r.begin(),r.end());if(r<v)return;}while(next_permutation(p.begin(),p.end()));
  patterns.push_back(v);return;
 }
 for(int j=lo;j<8;j++){v[n]=j;pat(v,n+1,j);}
}
U checks=0,limit,probes=0;
pair<U,U> test(array<int,3>s){
 vector<R const*> rows[3];
 for(int i=0;i<3;i++)rows[i]=filtered(s[i],s[i]&~(s[(i+1)%3]|s[(i+2)%3]));
 array<int,3>P{0,1,2};sort(P.begin(),P.end(),[&](int a,int b){return rows[a].size()<rows[b].size();});
 auto A=embed(rows[P[0]],s[P[0]],1),B=embed(rows[P[1]],s[P[1]],2),H=embed(rows[P[2]],s[P[2]],3);
 cerr<<" rows "<<A.size()<<","<<B.size()<<","<<H.size();
 if(A.empty())return {0,0};
 int K=(H.size()+63)/64;vector<U> col(4096*K),lt(62*5*K);
 array<array<int,5>,62> ct{};
 for(int i=0;i<H.size();i++){int j=i/64;U b=1ull<<(i%64);
  for(int f:H[i].f)col[f*K+j]|=b;
  for(int q=0;q<62;q++)for(int k=H[i].c[q]+1;k<5;k++){lt[(5*q+k)*K+j]|=b;ct[q][k]++;}
 }
 U good=0,ghosts=0;
 for(auto &a:A)for(auto&b:B){
  if(++checks>limit)throw 3;
  vector<pair<int,int>> requirements;
  for(int i=0;i<62;i++){
   int z=4-a.c[i]-b.c[i];if(z<=0)continue;
   if(ct[i][z]==H.size()){requirements={{-1,0}};break;}
   if(ct[i][z])requirements.push_back({ct[i][z],(5*i+z)*K});
  }
  if(!requirements.empty()&&requirements[0].first<0)continue;
  sort(requirements.rbegin(),requirements.rend());
  for(int d=0;d<K;d++){
   U Q=d==K-1&&H.size()%64?(1ull<<(H.size()%64))-1:~0ull;
   for(auto [k,i]:requirements){Q&=~lt[i+d];if(!Q)break;}
   if(!Q)continue;
   good+=popcount(Q);
   for(auto x:a.f){if(!Q)break;for(auto y:b.f){Q&=~col[(x^y)*K+d];if(!Q)break;}}
   if(Q)ghosts+=popcount(Q);
  }
 }
 return {good,ghosts};
}
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream ts(argv[1]);int n;U f;string cs;limit=stoull(argv[3]);
 while(ts>>dec>>n>>hex>>f>>cs){assert(n>=1&&n<=4&&cs.size()==bit(n));D[n].push_back({f,cs});}
 assert(D[1].size()==1&&D[2].size()==4&&D[3].size()==70&&D[4].size()==9381);
 array<int,6> z{};pat(z,0,1);int done=0;U all=0,bad=0;
 for(auto &z:patterns){
  array<int,3>s{};int rank=0,n4=0;
  for(int i=0;i<6;i++)for(int j=0;j<3;j++)if(z[i]&bit(j))s[j]|=bit(i);
  bool yes=true;for(int a:s){if(sc(a)>4||!a)yes=false;if(sc(a)==4)n4++;}
  if(!yes || n4!=atoi(argv[2]))continue;
  if(n4==3&&all_of(z.begin(),z.end(),[](int x){return sc(x)==2;}))continue; // separately verified balanced Helly
  cerr<<"pattern ";for(int q:z)cerr<<q;
  try{auto [c,g]=test(s);all+=c;bad+=g;++done;cerr<<": "<<c<<" robust, "<<g<<" ghosts cumulative "<<checks<<endl;}
  catch(int){cerr<<" UNKNOWN after "<<checks<<" pairs"<<endl;return 3;}
 }
 cout<<"COMPLETE "<<done<<" patterns "<<all<<" robust envelopes, "<<bad<<" ghosts, "<<checks<<" pairs"<<endl;
 return bad?42:0;
}
