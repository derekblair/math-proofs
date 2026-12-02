#include <bits/stdc++.h>
using namespace std;
using vi=vector<int>;
const string TS="pqhbn";
int d[5]={5,5,6,7,9};
bool hit(int l,int m){return (l+m<=8 && 8<=l+2*m)||(l+m<=16&&16<=l+2*m)||(l+m<=32&&32<=l+2*m);}
int at(int x){return 1<<x;}
int pop(int x){return __builtin_popcount((unsigned)x);}
int fst(int x){return __builtin_ctz((unsigned)x);}
vi ix(int x){vi out;for(;x;x&=x-1)out.push_back(fst(x));return out;}
int main(){
 uint64_t graph=0,color=0,part=0,left=0;
 for(int u:{4,6,7,8})for(int v:{5,6,7,8})for(int w:{3,6,7,8}){
  vi e{u,v,w},names;
  for(int x:e)if(x>=6 && find(names.begin(),names.end(),x)==names.end())names.push_back(x);
  bool ok=true;for(int i=0;i<(int)names.size();i++)if(names[i]!=6+i)ok=false;
  if(!ok)continue;
  int n=6+names.size(), lim=1<<n;
  vector<array<int,3>> list{{3,u,5},{4,v,3},{5,w,4}};
  vi base(n),fac(lim);
  auto join=[&](int a,int b){base[a]|=at(b);base[b]|=at(a);};
  auto face=[&](int a,int b,int c){fac[at(a)|at(b)|at(c)]=1;};
  join(0,1);join(1,2);join(2,0);face(0,1,2);
  face(0,1,3);face(1,2,4);face(2,0,5);
  for(int a=0;a<3;a++){
   auto t=list[a];for(int x:t)join(a,x);
   for(int j=0;j<2;j++){join(t[j],t[j+1]);face(a,t[j],t[j+1]);}
  }
  int ebase=0;for(int a:base)ebase+=pop(a);ebase/=2;
  vector<array<int,2>> extras;
  for(int i=3;i<n;i++)for(int j=i+1;j<n;j++)if(!(base[i]&at(j)))extras.push_back({i,j});
  for(int z=0;z<(1<<(int)extras.size());z++){
   int mm=ebase+pop(z);if(mm>3*n-3)continue;
   vi G=base,D(n);bool invalid=false;
   for(int x:ix(z)){auto [a,b]=extras[x];G[a]|=at(b);G[b]|=at(a);}
   for(int a=0;a<n;a++){D[a]=pop(G[a]);if(D[a]>9)invalid=true;}
   if(invalid)continue;
   graph++;
   vi ps(lim),q(lim),cycle(lim);
   for(int S=1;S<lim;S++){
    int a=fst(S), R=S^at(a);ps[S]=ps[R]+pop(G[a]&R);
    int f=at(a);
    while(true){int g=f;for(int x:ix(f))g|=G[x]&S;if(f==g)break;f=g;}
    if(S!=f)continue;
    if(pop(S)==1)q[S]=1;
    else for(int x:ix(S)){
     int B=S^at(x);if(!q[B])continue;
     int h=B&G[x],s=pop(h);if(!s)continue;
     if(s==1){q[S]=1;break;}
     if(s>=5)continue;
     int f=fst(h);vi l(n);int qq=0,maxd=0;
     for(int a:ix(h)){
      for(int b:ix(h^(at(a))))if(fac[at(x)|at(a)|at(b)])l[a]|=at(b);
      qq+=pop(l[a]);maxd=max(maxd,pop(l[a]));
     }
     if(maxd>2||qq!=2*(s-1))continue;
     int visited=at(f);
     while(true){int z=visited;for(int a:ix(visited))z|=l[a];if(visited==z)break;visited=z;}
     if(visited==h){q[S]=1;break;}
    }
    if(!q[S] && ps[S]==pop(S)){
     int h=S;
     while(true){
      int t=h;
      for(int x:ix(h))if(pop(G[x]&h)==1){h^=at(x);break;}
      if(h==t)break;
     }
     if(pop(h)==3||pop(h)==4)cycle[S]=h;
    }
   }
   vector<array<int,3>> patches;
   for(int S=1;S<lim;S++)if(pop(S)>=2 && (q[S]||cycle[S]))patches.push_back({S,2*ps[S],cycle[S]});
   // Lowest face count first, as inexpensive branch tests.
   sort(patches.begin(),patches.end(),[](auto A,auto B){return pop(A[0])!=pop(B[0])?pop(A[0])<pop(B[0]):A<B;});
   vi t(n,1);
   function<void(int,int)> assign=[&](int i,int marks){
    if(i<n){
     for(int k=0;k<5;k++){
      bool adjacent_p0=false;
      if(k==0)for(int j=3;j<i;j++)if(t[j]==0&&(G[j]&at(i)))adjacent_p0=true;
      if(d[k]<D[i]||adjacent_p0)continue;
      t[i]=k;assign(i+1,marks|(k==1?at(i):0));
     }
     return;
    }
    for(int j=3;j<n;j++)if(t[j]==4)for(int a:ix(G[j]))if(t[a]!=1)return;
    color++;
    vi rem(n);int rr=0,nr=0;
    for(int j=0;j<n;j++){rem[j]=d[t[j]]-D[j];rr+=rem[j];nr+=(rem[j]>0);}
    if(mm==3*n-3&&(nr==1||nr==2||(nr==3&&rr==3)))return;
    // Unknown shared exterior marks are allowed only in clique groups
    // of at most three. They cannot be the mark of the central triple.
    vi gr={7};
    function<void(int)> partition=[&](int k){
     if(k){
      int a=fst(k),R=k^at(a);
      for(int X=R;;X=(X-1)&R){
       if(pop(X)<=2 && (X&G[a])==X && (pop(X)!=2 || (G[fst(X)]&(X^at(fst(X)))))){
        gr.push_back(X|at(a));partition(R^X);gr.pop_back();
       }
       if(!X)break;
      }
      return;
     }
     // A P1 whose mark's missing pockets are not inside selected graph
     // must have at least as many available neighbors as missing P1 faces.
     for(int g:gr)if(pop(g)<3)for(int a:ix(g))if(rem[a]<3-pop(g))return;
     part++;
     vi sd(lim);
     for(int j=1;j<lim;j++)sd[j]=sd[j&(j-1)]+d[t[fst(j)]];
     for(auto [S,L,countcy]:patches){
      if(countcy && !(sd[countcy]<(pop(countcy)==3?18:22)))continue;
      int m=0;
      for(int g:gr){int b=pop(g&S);m+=(b>0&&b<3);}
      if(hit(sd[S]-L,m))return;
     }
     left++;
     assert(n==6 && mm==15 && (D==vi{5,5,5,5,5,5}));
     assert(find(t.begin(),t.end(),4)==t.end());
     bool deficit=false;for(int a=3;a<n;a++)deficit|=t[a]>=2;
     assert(deficit || (t==vi{1,1,1,1,1,1} && gr==vi{7,56}));
     if(left<=100){
      cout<<"LEFT "<<u<<","<<v<<","<<w<<" "<<n<<" "<<mm<<" ";
      for(int a:t)cout<<TS[a];
      cout<<" ";
      for(int g:gr)cout<<g<<",";
      cout<<" ";
      for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(G[a]&at(b))cout<<a<<b<<",";
      cout<<"\n";cout.flush();
     }
    };partition(marks);
   };
   assign(3,0);
  }
 }

 assert(graph==625 && color==628583 && part==172703 && left==8);
 cout<<"LEDGER "<<graph<<" "<<color<<" "<<part<<" "<<left<<"\n";
}
