#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
F unmatched(End const&e){
 F f;
 static int pal[]{0,3,1,2};
 for(int q=0;q<256;q++){
  int p=q>>4,v=q&15,z=2;
  for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));
  if(!(e.f[z>>6]>>(z&63)&1))f.set(q);
 }
 F f1=tr(f,tau);
 for(int j=0;j<4;j++)f.b[j]&=f1.b[j];
 return f;
}
C demand(End const&e){
 C c;int mo[2]={idC(pt(0,1)),idC(pt(1,0))};
 for(int m=0;m<16;m++){
  unsigned r=0;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
   int d=idC(pt(a,b));
   if((!m||ok[product[d][mo[0]]][e.c[m<<1]])&&ok[product[d][mo[1]]][e.c[(m<<1)|1]])r|=pt(4-a,4-b);
  }
  c.a[m]=idC(canonC(r));
 }
 return c;
}
F eqs[16][4];
void initScalar(){
 for(int m=1;m<16;m++)for(int z=0;z<256;z++){
  int p=z>>4,v=z&15;
  int s=2*(popcount(unsigned(p&m))&1)+(popcount(unsigned(v&m))&1);
  eqs[m][s].set(z);
 }
}
bool enough(C c,F f){
 for(int m=1;m<16;m++){
  int type=0;for(int z=0;z<4;z++)if((eqs[m][z].b[0]&f.b[0])||(eqs[m][z].b[1]&f.b[1])||(eqs[m][z].b[2]&f.b[2])||(eqs[m][z].b[3]&f.b[3]))type|=1<<z;
  if(type<12)return false;
  if(type==15)continue;
  int p=type==12?idC(pt(1,1)):type==13?idC(pt(2,1)):idC(pt(1,2));
  if(!ok[c.a[m]][p])return false;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initScalar();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 auto exact=P[4];lower();auto lo=P[4];vector<int>ref;
 for(auto const&a:exact){
  auto it=find_if(lo.rbegin(),lo.rend(),[&](auto const&x){return !(x.f&~a.f);});
  if(it==lo.rend())return 4;
  ref.push_back(lo.rend()-it-1);
 }
 unordered_set<F,Hash>live;
 ifstream v0(argv[3]);F root;
 while(v0>>hex>>root.b[0]>>root.b[1]>>root.b[2]>>root.b[3]){
  for(int p=0;p<120;p++)live.insert(tr(root,pl[p]));
 }
 if(live.empty())return 5;
 cerr<<"literal surviving upper roots "<<live.size()<<endl;
 int midpoint=idC(pt(1,1));unordered_map<F,C,Hash> T;
 for(auto [u,v]:{pair{7,57},pair{7,58},pair{14,51}}){
  P[4]=lo;auto E0=overlapEnds(u,v);vector<bool>can(E0.size());
  for(int i=0;i<E0.size();i++)can[i]=live.contains(unmatched(E0[i]));
  P[4]=exact;auto E=overlapEnds(u,v);
  size_t tested=0,eligible=0,H=0,V=0,cut=0,scalar=0;
  for(int i=0;i<E.size();i++){
   int j=(i/exact.size())*lo.size()+ref[i%exact.size()];
   if(!can[j])continue;++tested;
   auto const&e=E[i];
   if(!ok[midpoint][e.c[1]])continue;++eligible;
   auto m=unmatched(e);if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   auto c=demand(e);
   if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;++cut;
   if(!enough(c,m))continue;++scalar;
   raise(T[m],c);
  }
  cerr<<"shape "<<u<<" "<<v<<" endpoint "<<E.size()<<" tested "<<tested<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cut<<" scalar "<<scalar<<endl;
 }
 vector<pair<F,C>> Q(T.begin(),T.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});ofstream out(argv[2]);
 for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
 cerr<<"DONE literal targets "<<Q.size()<<endl;
}
