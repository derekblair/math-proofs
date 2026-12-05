#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using Y=array<int,64>;
using Vec=array<int,3>;
using Hist=vector<pair<int,int>>;
constexpr int JN=21,NN=2*16*JN;
array<U,64> Chi;
array<vector<pair<int,int>>,2*JN> Utab;
array<vector<int>,16> Vtab;
array<int,2*JN> Umin;
array<int,16> Vmin;
struct Form{U q,phase;array<U,64> Q;};

int main(int argc,char**argv){
 assert(argc==4);
 int t=atoi(argv[1]),w=atoi(argv[2]),r=atoi(argv[3]),n=t-w,z=t-2*w;
 assert(0<=w&&2*w<=t&&2<=r&&r<=6&&0<=z&&z<JN&&8<=t&&t<=20&&(t%2==0));
 int costmax=100-2*t-32;
 auto table=[&](int Q,int j)->vector<pair<int,int>>&{return Utab[Q*JN+j];};
 for(int active=0;active<=1;active++){
  vector<int>L=active?vector<int>{-3,-1,1,3}:vector<int>{-2,0,2};
  for(int a:L)for(int b:L)for(int c:L)for(int d:L){
   int j=abs(a+b+c+d);
   if(j>=JN)continue;
   int h=(a==0)+(b==0)+(c==0)+(d==0),k=(abs(a)==1)+(abs(b)==1)+(abs(c)==1)+(abs(d)==1);
   table(active,j).emplace_back(h+2*k,h);
  }
  for(int j=0;j<JN;j++){
   auto &L=table(active,j);sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
   Umin[active*JN+j]=L.empty()?100:L[0].first;
  }
 }
 const vector<int>L{-14,-6,2,10};
 for(int a:L)for(int b:L)for(int c:L)for(int d:L){
  int y=(a+b+c+d)/4;
  int k=(a==-6||a==2)+(b==-6||b==2)+(c==-6||c==2)+(d==-6||d==2);
  Vtab[(y+14)/2].push_back(k);
 }
 for(int j=0;j<16;j++){
  auto &L=Vtab[j];sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
  Vmin[j]=L.empty()?100:L[0];
 }
 array<int,64> cross{};
 unsigned pmask=0;
 for(int x=0;x<64;x++){
  int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++){
   if(x>>i&1&&x>>j&1)cross[x]|=1u<<k;
   if(i<r&&j<r)pmask|=1u<<k;
  }
  for(int a=0;a<64;a++)if(popcount(unsigned(a&x))&1)Chi[a]|=1ull<<x;
 }
 set<unsigned> seen;
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<15);u++){
  if(seen.count(u&pmask))continue;
  array<int,6> g{};int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  U image=0,q=0,p=0;
  for(int b=0;b<64;b++){
   int a=0;for(int i=0;i<6;i++)a|=(popcount(unsigned(b&g[i]))&1)<<i;
   image|=1ull<<a;
   if(popcount(u&unsigned(cross[b]))&1){q|=1ull<<b;p|=1ull<<a;}
  }
  if(image!=~0ull)continue;
  seen.insert(u&pmask);
  bool negative=popcount(q)>32;
  Form A{q,negative?~p:p,{}};
  for(int s=0;s<64;s++)for(int a=0;a<64;a++)
   if(((p>>(a^s))&1)^!negative)A.Q[s]|=1ull<<a;
  for(U b:A.Q)assert(popcount(b)==36);
  forms.push_back(A);
 }
 cerr<<"restricted polar forms "<<forms.size()<<endl;
 map<Hist,U> cache;
 auto scalar=[&](const Hist& H)->U{
  auto f=cache.find(H);if(f!=cache.end())return f->second;
  array<array<U,3>,64>D{},X{};
  assert(costmax<64);
  D[0][0]=1;
  for(auto [id,n]:H){
   int q=id/(16*JN),y=id/JN%16,j=id%JN;
   vector<Vec> L;
   for(auto [c,h]:table(q,j))for(int u:Vtab[y])L.push_back({c,h,u});
   for(int i=0;i<n;i++){
    X={};
    for(int c=0;c<=costmax;c++)for(int h=0;h<3;h++)if(D[c][h])
     for(auto [a,b,k]:L)if(c+a<=costmax)X[c+a][min(2,h+b)]|=D[c][h]<<k;
    D=X;
   }
  }
  U ans=0;
  for(int m=16;m+t<=48;m++)if((m+t)%4==0){
   int c=100-2*(t+m);
   if(D[c][2]>>m&1)ans|=1ull<<m;
  }
  cache.emplace(H,ans);
  return ans;
 };
 map<int,set<Y>> result;
 long long initial=0,rootOK=0,prefilter=0;
 for(U S,s;cin>>S>>s;){
  assert(s==0&&popcount(S)==n);
  vector<U> choices;
  function<void(U,int,U)> choose=[&](U E,int k,U B){
   if(!k){choices.push_back(B);return;}
   for(;E;E&=E-1){if(popcount(E)<k)break;U q=E&-E;choose(E^q,k-1,B|q);}
  };
  choose(S,w,0);
  map<U,vector<const Form*>> eq;
  for(const auto &F:forms)eq[F.q&S].push_back(&F);
  initial+=forms.size()*choices.size();
  for(U marks:choices)for(const auto& [sig,bank]:eq){
   Y W{};U high=0,low=0;int omega=0;bool over=false;
   for(int a=0;a<64;a++){
    U E=sig^Chi[a];int v=t-2*(popcount(S&E)+popcount(marks&E));
    W[a]=v;over|=abs(v)>18;omega+=v%3!=0;
    if(v>6)high|=1ull<<a;
    if(v< -6)low|=1ull<<a;
   }
   if(over||omega>48-t)continue;
   for(const auto *form:bank){
   const auto&F=*form;
   if((F.phase&high)||(~F.phase&low))continue;
   Y y{};int m0=0;
   for(int a=0;a<64;a++){
    y[a]=-8+((F.phase>>a&1)?-W[a]:W[a]);
    assert(-14<=y[a]&&y[a]<=10);
    m0+=Vmin[(y[a]+14)/2];
   }
   m0=max(m0,16);
   while((t+m0)%4)m0++;
   if(m0+t>48)continue;
   rootOK++;
   U Z=S^marks;
   vector<int> outside;
   if(Z){
    int x0=countr_zero(Z);
    U span=1ull<<x0;
    for(U X=Z;X;X&=X-1){
     int x=countr_zero(X);
     if(span>>x&1){if(x!=x0)outside.push_back(x);continue;}
     const int v=x^x0;U added=0;
     for(U K=span;K;K&=K-1)added|=1ull<<(countr_zero(K)^v);
     span|=added;
    }
   }
   for(unsigned s=0;s<(1u<<outside.size());s++){
    U sign=0;for(size_t j=0;j<outside.size();j++)if(s>>j&1)sign|=1ull<<outside[j];
    array<U,JN>B{};array<int,64> J{};
    int c0=0;
    for(int a=0;a<64;a++){J[a]=abs(z-2*popcount(Z&(sign^Chi[a])));B[J[a]]|=1ull<<a;}
    for(int j=0;j<=z;j+=2)if(B[j])c0+=popcount(B[j])*Umin[j];
    for(int rel=0;rel<64;rel++){
     int c=c0;U mask=F.Q[rel];
     for(int j=0;j<=z;j+=2)if(B[j])c+=popcount(B[j]&mask)*(Umin[JN+j]-Umin[j]);
     if(c>100-2*(t+m0))continue;
     for(int u=0;u<(z?64:1);u++){
      U A=F.Q[rel^u];
      prefilter++;
      array<int,NN>N{};
      for(int a=0;a<64;a++)N[((A>>a&1)*16+(y[a]+14)/2)*JN+J[a^u]]++;
      Hist H;for(int i=0;i<NN;i++)if(N[i])H.emplace_back(i,N[i]);
      for(U F=scalar(H);F;F&=F-1)result[countr_zero(F)].insert(y);
     }
    }
   }
  }
 }
 }
 cerr<<initial<<" roots, "<<rootOK<<" mean-cap, "<<prefilter<<" scalar prefilter, "<<cache.size()<<" histograms"<<endl;
 for(auto &[m,B]:result){
  cerr<<"m "<<m<<" "<<B.size()<<" ordered mean profiles"<<endl;
  for(auto y:B){cout<<m;for(int a:y)cout<<' '<<a;cout<<'\n';}
 }
}
