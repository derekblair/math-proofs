#define main saved
#include "report.cpp"
#undef main
struct G{int a,b,k;};
array<int,4> model(G g,int m,int a,int b){
 array<int,4>w{};
 if(!(a|b)){w[0]=4;return w;}
 if(g.k==0){
  auto w2=contraction(a,b);
  for(int j=0;j<4;j++)w[j]=2*w2[j];
  return w;
 }
 for(int s=1;s<4;s++)for(int o=1;o<4;o++)if(o!=s){
  for(int r=0;r<2;r++)if(m==2||m==r){
   int f=r==0?s:o;
   if((!a||a==(g.k==1?f:o))&&(!b||b==(g.k==1?o:f)))w[s]+=m==2?1:2;
  }
 }
 return w;
}
bool uni(G g,int m){return g.k==0||m==2;}
struct Summary{
 int k=0,x=0,m=0;
 void add(int a){if(a)k++,x^=a,m|=1<<a;}
 uint64_t cost()const{return basic(k,x,m);}
};
int modes(G g){return g.k==0?1:3;}
uint64_t single(G g){
 array<uint64_t,3>S{};
 for(auto &d:duals){
  if(d[8]&&d[8]!=1)continue;
  Summary r;
  for(int q=0;q<14;q++)if(q!=8&&q!=g.a&&q!=g.b)r.add(d[q]);
  Summary p=r;p.add(d[g.a]);p.add(d[g.b]);auto b=p.cost();
  for(int m=0;m<modes(g);m++){
   auto W=model(g,m,d[g.a],d[g.b]);
   uint64_t v=0;
   for(int c=0;c<4;c++)if(W[c]){auto z=r;z.add(c);v+=W[c]*(z.cost()>>2);}
   S[m]+=uni(g,m)?min(v,b):v;
  }
 }
 return *min_element(S.begin(),S.begin()+modes(g));
}
uint64_t two(G g,G h){
 uint64_t S[3][3]{};
 for(auto&d:duals){
  if(d[8]&&d[8]!=1)continue;
  Summary r;
  for(int q=0;q<14;q++)if(q!=8&&q!=g.a&&q!=g.b&&q!=h.a&&q!=h.b)r.add(d[q]);
  int a=d[g.a],b=d[g.b],c=d[h.a],e=d[h.b];
  uint64_t Z[4][4],ZA[4],ZB[4];
  auto rr=r;rr.add(a);rr.add(b);rr.add(c);rr.add(e);
  auto un=rr.cost();
  for(int i=0;i<4;i++){
   auto t=r;t.add(i);t.add(c);t.add(e);ZA[i]=t.cost()>>2;
   t=r;t.add(i);t.add(a);t.add(b);ZB[i]=t.cost()>>2;
   for(int j=0;j<4;j++){auto z=r;z.add(i);z.add(j);Z[i][j]=z.cost()>>4;}
  }
  for(int m=0;m<modes(g);m++)for(int n=0;n<modes(h);n++){
   auto A=model(g,m,a,b),B=model(h,n,c,e);
   uint64_t w=0;
   for(int i=0;i<4;i++)for(int j=0;j<4;j++)w+=A[i]*B[j]*Z[i][j];
   if(uni(h,n)){
    uint64_t v=0;for(int i=0;i<4;i++)v+=A[i]*ZA[i];w=min(w,v);
   }
   if(uni(g,m)){
    uint64_t v=0;for(int i=0;i<4;i++)v+=B[i]*ZB[i];w=min(w,v);
   }
   if(uni(g,m)&&uni(h,n))w=min(w,un);
   S[m][n]+=w;
  }
 }
 uint64_t ans=UINT64_MAX;
 for(int m=0;m<modes(g);m++)for(int n=0;n<modes(h);n++)ans=min(ans,S[m][n]);
 return ans;
}
uint64_t attached(int u,G g){
 uint64_t S[8][3]{};
 for(auto&d:duals){
  if(d[8]&&d[8]!=1)continue;
  Summary r;
  for(int q=0;q<14;q++)if(q!=8&&q!=u&&q!=g.a&&q!=g.b)r.add(d[q]);
  int v=d[u],a=d[g.a],b=d[g.b];
  uint64_t Z[4][4],za[4];
  for(int i=0;i<4;i++){
   auto z=r;z.add(i);z.add(a);z.add(b);za[i]=z.cost();
   for(int j=0;j<4;j++){auto z=r;z.add(i);z.add(j);Z[i][j]=z.cost()>>2;}
  }
  for(int x=0;x<8;x++)for(int m=0;m<modes(g);m++){
   auto W=model(g,m,a,b);
   uint64_t y=0;
   for(int s=0;s<4;s++){
    if(!v){if(s)continue;}
    else{
     if(!s)continue;
     int U[2],j=0;for(int t=1;t<4;t++)if(t!=s)U[j++]=t;
     if(U[(x>>(s-1))&1]!=v)continue;
    }
    uint64_t c=0;for(int j=0;j<4;j++)c+=W[j]*Z[s][j];
    y+=uni(g,m)?min(c,za[s]):c;
   }
   S[x][m]+=y;
  }
 }
 uint64_t ans=UINT64_MAX;
 for(auto&row:S)for(int m=0;m<modes(g);m++)ans=min(ans,row[m]);
 return ans;
}
int main(){
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a||b!=1)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 vector<G> H;
 for(int a=0;a<14;a++)for(int b=a+1;b<14;b++)if(a!=8&&b!=8)
  for(int k=0;k<3;k++)if(auto w=single({a,b,k});w>=Den)H.push_back({a,b,k});
 cout<<"hard sibling groups "<<H.size()<<endl;
 uint64_t maxa=0,maxb=0;
 int a=0,b=0,c=0,d=0;
 for(int i=0;i<H.size();i++){
  auto g=H[i];
  for(int q=i+1;q<H.size();q++){
   auto h=H[q];
   if(g.a==h.a||g.a==h.b||g.b==h.a||g.b==h.b)continue;
   auto w=two(g,h);
   ++a;b+=(w<Den);maxa=max(maxa,w);
   if(w>=Den)cout<<"A hard "<<g.a<<" "<<g.b<<" "<<g.k<<" "<<h.a<<" "<<h.b<<" "<<h.k<<" "<<w<<endl;
  }
  for(int u=0;u<14;u++)if(u!=8&&u!=g.a&&u!=g.b){
   auto w=attached(u,g);
   ++c;d+=(w<Den);maxb=max(maxb,w);
   if(w>=Den)cout<<"B hard "<<u<<" "<<g.a<<" "<<g.b<<" "<<g.k<<" "<<w<<endl;
  }
 }
 cout<<"disjoint "<<b<<"/"<<a<<" max "<<maxa<<"; attached "<<d<<"/"<<c<<" max "<<maxb<<" denominator "<<Den<<endl;
}
