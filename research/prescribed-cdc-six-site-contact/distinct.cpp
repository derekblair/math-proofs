#define main prior
#include "base.cpp"
#undef main
int affrank(H x){
 if(!x)return 0;int base=__builtin_ctz(x);array<int,5> b{};int r=0;
 for(H u=x;u;u&=u-1){
  int a=__builtin_ctz(u)^base;
  for(int j=4;j>=0;j--)if(a>>j&1){if(b[j])a^=b[j];else{b[j]=a;++r;break;}}
 }
 return r;
}
int main(){
 array<int,6>p{0,1,2,3,4,5};do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<720;i++)for(int t=0;t<2;t++)for(int j=0;j<32;j++)tab[i][t][j]=H(1)<<apply(j,t,perms[i]);
 array<set<U>,64>D;
 for(int i=0;i<6;i++)D[1<<i].insert(mk(1,1<<((1<<i)&31)));
 for(int m=1;m<=63;m++)for(int i=(m-1)&m;i;i=(i-1)&m)if(i<(m^i))
  for(U a:D[i])for(U b:D[m^i])D[m].insert(mk(sum(low(a),low(b)),sum(high(a),low(b))|sum(low(a),high(b))));
 for(U a:D[63])add(a);
 int mP=32,mV=32,cf=0;U badA=0,badB=0,probes=0;
 for(auto a:orbits)for(U b:D[63]){
  H p=sum(low(a.base),low(b)),v=sum(high(a.base),low(b))|sum(low(a.base),high(b));++probes;
  mP=min(mP,__builtin_popcount(p));mV=min(mV,__builtin_popcount(v));
  if(affrank(~v)==5){cf++;badA=a.base;badB=b;}
 }
 cout<<D[63].size()<<" labelled "<<orbits.size()<<" orbits probes "<<probes<<" first full/full min P/V "<<mP<<"/"<<mV<<", complement affine-span5 "<<cf<<" last "<<hex<<badA<<" "<<badB<<endl;
}
