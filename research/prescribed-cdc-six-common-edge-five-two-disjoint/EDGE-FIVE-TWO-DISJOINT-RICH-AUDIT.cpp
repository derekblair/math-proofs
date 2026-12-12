#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"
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
int phi[256];
F unmatched2(End const&e,Part const&small){
 F f;vector<int>s;
 for(U t=small.f;t;t&=t-1)s.push_back(packed(3,countr_zero(t),true));
 for(int q=0;q<256;q++){
  bool found=false;
  for(int t:s){
   int z=phi[q]^t;found|=e.f[z>>6]>>(z&63)&1;
  }
  if(!found)f.set(q);
 }
 F f1=tr(f,tau);for(int j=0;j<4;j++)f.b[j]&=f1.b[j];
 return f;
}
C demand2(End const&e,Part const&s){
 C c;
 for(int m=0;m<16;m++){
  unsigned r=0;
  for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
   int d=idC(pt(a,b)),x=m<<1;
   if((!m||ok[product[d][s.c[x&3]]][e.c[x]])&&ok[product[d][s.c[(x|1)&3]]][e.c[x|1]])r|=pt(4-a,4-b);
  }
  c.a[m]=idC(canonC(r));
 }
 return c;
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;init();initC();initScalar();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 static int pal[]{0,3,1,2};
 for(int q=0;q<256;q++){
  int p=q>>4,v=q&15,z=0;
  for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));
  phi[q]=z;
 }
 int absent=idC(pt(0,1));unordered_map<F,C,Hash> T;
 for(int s:{3,5,6,12,7,13}){
  if(argc==4&&string(argv[3])!="audit"&&atoi(argv[3])!=s)continue;
  auto E=endpoints(s);size_t eligible=0,H=0,V=0,cut=0,scalar=0;
  for(auto const&e:E)for(auto const&t:P[2]){
   if(!ok[product[t.c[1]][absent]][e.c[1]])continue;++eligible;
   auto m=unmatched2(e,t);if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   auto c=demand2(e,t);
   if(argc==4&&string(argv[3])=="audit"&&eligible%97==0){
    for(U x:e.f)cout<<hex<<x<<" ";
    for(int i=1;i<32;i++)cout<<unsigned(e.c[i])<<" ";
    cout<<t.f<<" ";
    for(int i=0;i<4;i++)cout<<unsigned(t.c[i])<<" ";
    for(U x:m.b)cout<<x<<" ";
    for(int i=0;i<16;i++)cout<<unsigned(c.a[i])<<" ";
    cout<<endl;
   }
   if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;++cut;
   if(!enough(c,m))continue;++scalar;
   raise(T[m],c);
  }
  cerr<<"shape "<<s<<" endpoint "<<E.size()<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cut<<" scalar "<<scalar<<endl;
 }
 vector<pair<F,C>> Q(T.begin(),T.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});ofstream out(argv[2]);
 for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
 cerr<<"DONE literal targets "<<Q.size()<<endl;
}
