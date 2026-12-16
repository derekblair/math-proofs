#include "helpers.cpp"
#include <unordered_map>
struct H{uint32_t lo; uint8_t bits;array<uint8_t,3> c;auto operator<=>(H const&)const=default;};
int map0(int omit,int q){int r=0,j=0;for(int i=0;i<6;i++)if(i!=omit){r|=(q>>i&1)<<j;++j;}return r;}
#ifndef ONE_CROSS_LIB
int main(int argc,char**argv){
 if(argc!=2&&argc!=3)return 2;init();initC();initJ();
 set<H>T[2],V;ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31||hats(f))continue;
  set<pair<F,array<uint8_t,16>>> done;
  auto al=cabs(f);
  for(int k=0;k<120;k++){
   auto g=tr(f,pl[k]);auto cg=cp(c,k);
   if(!done.insert({g,cg.a}).second)continue;
   H v{},t1{},t2{};
   for(int r=1;r<=3;r++){
    v.c[r-1]=get(cg,map0(0,r));t1.c[r-1]=get(cg,map0(1,r));t2.c[r-1]=get(cg,map0(2,r));
   }
   auto gl=al?cabs(g):0;
   each(g,[&](int z){
    int p=z>>4,w=z&15;
    auto b=colJ[2][1][z];
    t1.lo|=1u<<low(colJ[1][1][z]);t1.bits|=1<<(p&1);
    t2.lo|=1u<<low(b);t2.bits|=1<<((p&1)|((p^w)&2));
    if(gl>>p&1){v.lo|=1u<<low(colJ[0][0][z]);v.bits|=1<<(p&1);}
   });
   T[0].insert(t1);T[1].insert(t2);if(gl)V.insert(v);
  }
 }
 cerr<<"head counts "<<T[0].size()<<" "<<T[1].size()<<" "<<V.size()<<endl;
 int compat[18][18]{};
 for(int i=0;i<18;i++)for(int j=0;j<18;j++)eachPair(masks[i],[&](int a,int b){eachPair(masks[j],[&](int c,int d){compat[i][j]|=a+c>=4&&b+d>=4;});});
 using Key=tuple<uint32_t,uint8_t,uint8_t>;
 map<Key,set<array<uint8_t,3>>> groups[2];
 for(int i:{0,1}){
  for(auto t:T[i])for(auto v:V){
   array<uint8_t,3> c;for(int m=0;m<3;m++)c[m]=product[t.c[m]][v.c[m]];
   groups[i][{xorprod(t.lo,v.lo),t.bits,v.bits}].insert(c);
  }
 }
 vector<tuple<uint32_t,Key,set<array<uint8_t,3>> const*>> right;
 size_t leftEnd=0,rightEnd=0;
 for(auto const&[q,v]:groups[1]){right.push_back({swaplow(get<0>(q)),q,&v});rightEnd+=v.size();}
 for(auto const&[k,A]:groups[0])leftEnd+=A.size();
 cerr<<"projection groups "<<groups[0].size()<<" "<<groups[1].size()<<", cohorts "<<leftEnd<<" "<<rightEnd<<endl;
 bool meet[4][4][16][4]{};
 for(int l=0;l<4;l++)for(int a=0;a<4;a++)for(int r=0;r<16;r++)for(int v=0;v<4;v++)
  for(int z=0;z<4;z++)if(r>>z&1)for(int b=0;b<2;b++)
   meet[l][a][r][v] |= bool(a>>(z&1)&1)&&bool(v>>b&1)&&bool(l>>((z>>1)^b)&1);
 uint64_t chi=0,n=0,geom=0;
 for(auto const&[k,A]:groups[0]){
  auto [lo,p,q]=k;
  for(auto const&[sw,key,pB]:right){
   auto [old,s,t]=key;
   if(lo&sw || meet[p][q][s][t])continue;
   auto const&B=*pB;chi+=uint64_t(A.size())*B.size();
   bool yes=false;
   for(auto a:A)for(auto b:B)if(compat[a[0]][b[1]]&&compat[a[1]][b[0]]&&compat[a[2]][b[2]]){
    yes=true;
    if(n++<20||argc==3)cout<<hex<<lo<<" "<<old<<dec<<" codes "<<int(p)<<","<<int(q)<<","<<int(s)<<","<<int(t)<<" caps "<<int(a[0])<<","<<int(a[1])<<","<<int(a[2])<<" "<<int(b[0])<<","<<int(b[1])<<","<<int(b[2])<<endl;
   }
   geom+=yes;
  }
 }
 cout<<"cohort pairs "<<uint64_t(leftEnd)*rightEnd<<" strict-line miss "<<chi<<" 3-cut relaxed misses "<<n<<" projected groups "<<geom<<endl;
}
#endif
