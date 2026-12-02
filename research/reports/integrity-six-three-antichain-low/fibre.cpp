#include <bits/stdc++.h>
#include <cassert>
using namespace std; using V=vector<int>; using I=__int128_t;
int S=512,M=729;using F=array<int,729>;
vector<array<int,7>> W;
int chamber[729];
F fibres(const V&D){
 int n=D.size(); F ans{}; int N=1<<n;
 int req[512]={},le[512]={1};bool ideal[512]={true};
 for(int x=1;x<N;x++){
  int b=x&-x;req[x]=req[x-b]|D[__builtin_ctz(b)];ideal[x]=!(req[x]&~x);
  for(int z=x;z;z&=z-1){int v=__builtin_ctz(z);if(!(D[v]&x))le[x]+=le[x^(1<<v)];}
 }
 array<int,3>P={0,1,2};int O=N-8;
 do {
  int a=P[0],b=P[1],c=P[2]; if((D[a]>>b&1)||(D[a]>>c&1)||(D[b]>>c&1))continue;
  for(int A=O;;A=(A-1)&O){
   if(ideal[A]&&!(D[a]&~A)){
    int rem=O^A,X=A|1<<a;
    for(int B=rem;;B=(B-1)&rem){
     int Y=X|B;
     if(ideal[Y]&&!(D[b]&~Y)){
      int r=rem^B;
      for(int C=r;;C=(C-1)&r){
       int Z=Y|1<<b|C;
       if(ideal[Z]&&!(D[c]&~Z)){
        const int w[]={81,9,1};
        int z=w[a]*__builtin_popcount(A)+w[b]*__builtin_popcount(Y)+w[c]*__builtin_popcount(Z);
        ans[z]+=le[A]*le[B]*le[C]*le[r^C];
       }
       if(!C)break;
      }
     }
     if(!B)break;
    }
   }
   if(!A)break;
  }
 }while(next_permutation(P.begin(),P.end()));
 return ans;
}
bool ok(const F&A,const F&B){
 int lo[6][2],hi[6][2];for(int h=0;h<6;h++){lo[h][0]=lo[h][1]=hi[h][1]=1;hi[h][0]=0;}
 for(int d=0;d<729;d++)if(A[d]){
  int h=chamber[d];assert(h>=0);
  if(1LL*B[d]*lo[h][1]<1LL*A[d]*lo[h][0])lo[h][0]=B[d],lo[h][1]=A[d];
  if(1LL*B[d]*hi[h][1]>1LL*A[d]*hi[h][0])hi[h][0]=B[d],hi[h][1]=A[d];
 }
 for(auto w:W)for(int s=0;s<2;s++){
  I num=0,den=1; auto &T=s?hi:lo;
  for(int j=0;j<6;j++)if(w[j+1]){
   num=num*T[j][1]+den*w[j+1]*T[j][0];den*=T[j][1];
  }
  if(s?3*num>2*den*w[0]:3*num<den*w[0])return false;
 }
 return true;
}
array<int,2> interval(const V&D,int x,const array<int,3>&O){
 int a=-1,b=3;
 for(int i=0;i<3;i++){
  if(D[x]>>O[i]&1)a=max(a,i);
  if(D[O[i]]>>x&1)b=min(b,i);
 }
 return {a,b};
}
bool robust(const V&D,const array<int,3>&maj){
 const int n=D.size();vector<pair<int,int>> Q;
 for(int x=0;x<n;x++)for(int y=max(3,x+1);y<n;y++){
  if((D[x]>>y&1)||(D[y]>>x&1))continue;
  if(x>=3&&interval(D,x,maj)!=interval(D,y,maj))continue;
  Q.emplace_back(x,y);
 }
 if(Q.empty())return false;
 const auto d=fibres(D);assert(accumulate(d.begin(),d.end(),0)>0);
 for(auto [x,y]:Q){V A=D;A[y]|=1<<x;if(ok(d,fibres(A)))return true;}
 return false;
}
V join(const V&A,const V&B){
 V C=A;int n=A.size();
 auto lift=[&](int x){return (x&7)|((x&~7)<<(n-3));};
 for(int i=0;i<3;i++) C[i]|=lift(B[i]);
 for(int i=3;i<(int)B.size();i++)C.push_back(lift(B[i]));
 for(int a=0;a<(int)C.size();a++) for(int b=0;b<(int)C.size();b++)if(C[b]>>a&1)C[b]|=C[a];
 return C;
}
int main(int argc,char**argv){
 array<int,3>P={0,1,2};int c=0;fill(chamber,chamber+729,-1);
 do {for(int z=0;z<729;z++){
  int a[]={z/81,z/9%9,z%9};if(a[P[0]]<a[P[1]]&&a[P[1]]<a[P[2]])chamber[z]=c;
 } c++;}while(next_permutation(P.begin(),P.end()));
 int k=atoi(argv[1]);const int I[]={0,1,1,2,3};
 array<int,3> maj=k==2?array<int,3>{0,2,1}:array<int,3>{0,1,2};
 ifstream in("edges"+to_string(I[k])),w("lp"+to_string(k));assert(in&&w);
 for(array<int,7>a;w>>a[0];){for(int j=1;j<7;j++)w>>a[j];W.push_back(a);}
 int n,m;in>>n>>m;vector<V>T(n);vector<bool>live(n);
 int kept=0;
 for(int i=0;i<n;i++){int z;in>>z;T[i].resize(z);for(int &x:T[i])in>>x;live[i]=!robust(T[i],maj);kept+=live[i];}
 vector<pair<int,int>> R; int p,q;
 while(in>>p>>q)if(live[p]&&live[q]&&!robust(join(T[p],T[q]),maj))R.emplace_back(p,q);
 ofstream o("major"+to_string(k));o<<kept<<" "<<R.size()<<"\n";
 V re(n,-1);int nn=0;
 for(int i=0;i<n;i++)if(live[i]){re[i]=nn++;o<<T[i].size();for(auto x:T[i])o<<" "<<x;o<<"\n";}
 for(auto [p,q]:R)o<<re[p]<<" "<<re[q]<<"\n";
 cout<<k<<" "<<n<<" -> "<<kept<<"; "<<m<<" -> "<<R.size()<<endl;
 return 0;
}
