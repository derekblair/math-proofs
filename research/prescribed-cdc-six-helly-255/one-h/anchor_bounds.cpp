#define ZERO_H_LIBRARY
#include "zero_h.cpp"

#include <set>
bool compatible(Sl a,Sl b,int mode){
 return (a.a[1]&b.a[2])||(a.a[2]&b.a[1])||
        (mode==1 && (a.a[0]&b.a[3]))||
        (mode==2 && (a.a[3]&b.a[0]));
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();
 vector<int> fix;array<int,5>push{};
 for(int p=0;p<120;p++)for(int a=0;a<5;a++)if(pm[p][1<<a]==16){
  if(a==4)fix.push_back(p);
  push[a]=p;
 }
 Sl sim[2][16];
 for(int i=0;i<16;i++){
  F H,V;
  for(int j=0;j<16;j++){H.set(16*j+i);V.set(16*i+j);}
  H.add(tr(H,tau));sim[0][i]=makeSl(H,0);sim[1][i]=makeSl(V,0);
 }
 ifstream in(argv[1]);ofstream out(argv[2]);
 set<uint32_t> signatures[3];set<pair<int,int>> pairs[3];
 array<int,3> num{},need{};
 F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int m=0;m<16;m++){int r;in>>r;c.a[m]=r;}
  if(support(f)!=31||hats(f))continue;
  unordered_set<F,Hash>done;
  for(int i=0;i<5;i++){
   int p=push[i], m=ub(get(c,1<<i));if(m<2)continue;
   F a=tr(f,pl[p]); C b=cp(c,p);
   if(done.contains(a))continue;
   for(int j:fix)done.insert(tr(a,pl[j]));
   Sl cur=makeSl(a,1);
   for(int mode=0;mode<3;mode++){
    if(mode!=2&&m<3)continue;
    num[mode]++;
    int H=0,L=0;
    for(int k=0;k<16;k++){
     if(!compatible(sim[0][k],cur,mode))H|=1<<k;
     if(!compatible(sim[1][k],cur,mode))L|=1<<k;
    }
    if(!H)continue;
    need[mode]++;
    signatures[mode].insert((H<<16)|L);pairs[mode].insert({popcount(unsigned(H)),popcount(unsigned(L))});
    out<<mode<<" "<<hex<<H<<" "<<L<<" ";for(auto z:a.b)out<<z<<" ";for(auto v:b.a)out<<unsigned(v)<<" ";out<<dec<<"\n";
   }
  }
 }
 for(int i=0;i<3;i++){
  cerr<<"mode "<<i<<" opponents "<<num[i]<<" potentially miss H "<<need[i]<<" distinct no-match signatures "<<signatures[i].size()<<" anchor counts ";
  for(auto [h,l]:pairs[i])cerr<<h<<"/"<<l<<" ";
  cerr<<endl;
 }
}
