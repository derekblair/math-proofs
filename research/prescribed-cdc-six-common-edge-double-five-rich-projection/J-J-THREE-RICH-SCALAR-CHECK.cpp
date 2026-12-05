#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
struct F {
 array<U,4> b{};
 void set(int i){b[i>>6] |= 1ull<<(i&63);}
};
template<class Fun> void each(F const&f,Fun cb){
 for(int i=0;i<4;i++) for(U u=f.b[i];u;u&=u-1)cb(64*i+countr_zero(u));
}
int tau[256];
void init(){for(int z=0;z<256;z++)tau[z]=z^(z>>4);}
using Wide=array<U,16>;
F minimal(int type,int a){
 F out;
 for(int t=0;t<16;t++){
  int z=type?16*t+a:16*a+t;
  out.set(z);if(type)out.set(tau[z]);
 }
 return out;
}
int colMap[6][2][256],flip[1024];
void initJ(){
 int pal[2][4]={{0,2,1,3},{0,3,1,2}},sw[4]={0,1,3,2};
 for(int m=0;m<6;m++)for(int t=0;t<2;t++)for(int z=0;z<256;z++){
  int k=0,p=z>>4,v=z&15,sum=1,w=0;
  for(int j=0;j<6;j++)if(j!=m){
   int q=k<4?2*(p>>k&1)+(v>>k&1):sum;
   if(k<4)sum^=q;++k;
   if(j<5)w|=pal[t][q]<<(2*j);
  }
  colMap[m][t][z]=w;
 }
 for(int z=0;z<1024;z++)for(int j=0;j<5;j++)flip[z]|=sw[z>>(2*j)&3]<<(2*j);
}
Wide fullEnd(int i,int j,F f,F g){
 Wide a{};
 each(f,[&](int r){each(g,[&](int s){int z=colMap[i][0][r]^colMap[j][1][s],q=flip[z];a[z>>6]|=1ull<<(z&63);a[q>>6]|=1ull<<(q&63);});});
 return a;
}
F inverse(Wide const&a,vector<int>const&known,int n,int t){
 F f;
 for(int z=0;z<256;z++){
  int v=colMap[n][t][z],w=colMap[n][t][tau[z]];bool hit=false;
  for(int u:known){
   int x=v^u,y=w^u;
   if((a[x>>6]>>(x&63)&1)||(a[y>>6]>>(y&63)&1)){hit=true;break;}
  }
  if(!hit)f.set(z);
 }
 return f;
}

int main(){
 init();initJ();
 vector<Wide>twoRich;
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int a=0;a<16;a++)for(int b=0;b<16;b++)twoRich.push_back(fullEnd(0,1,minimal(i,a),minimal(j,b)));
 const vector<pair<int,int>> rep{{0,1},{1,0},{0,2},{2,0},{1,2},{2,1},{2,3}};
 for(int h=0;h<rep.size();h++)for(int t=0;t<2;t++){
  int richm=t?rep[h].first:rep[h].second,thinm=t?rep[h].second:rep[h].first;
  int n=0,nonempty=0,highfull=0;
  for(int typ=0;typ<2;typ++)for(int b=0;b<16;b++){
   vector<int>q;each(minimal(typ,b),[&](int s){q.push_back(colMap[richm][!t][s]);});
   for(auto const&e:twoRich){
    ++n;auto f=inverse(e,q,thinm,t);
    int possible=0,points=0;
    each(f,[&](int z){int p=z>>4;possible|=p|((popcount(unsigned(p))&1)<<4);++points;});
    nonempty+=bool(points);highfull+=possible==31;
   }
  }
  cout<<"DONE "<<h<<" "<<t<<" all "<<n<<" nonempty inverse "<<nonempty<<" nonstem-scalar gate "<<highfull<<endl;
  if(highfull)return 2;
 }
}
