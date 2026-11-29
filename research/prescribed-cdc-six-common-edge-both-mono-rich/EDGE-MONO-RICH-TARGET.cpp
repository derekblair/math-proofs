#define EDGE_SMALL_LIBRARY
#include "EDGE-SMALL-AUDIT.cpp"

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
#ifndef EDGE_MONO_TARGET_LIBRARY
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;init();initC();
 ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 int midpoint=idC(pt(1,1));
 unordered_map<F,C,Hash> T;
 for(int s:{6,7}){
  auto E=endpoints(s);
  size_t eligible=0,H=0,V=0,cuts=0;
  for(auto&e:E){
   if(!ok[midpoint][e.c[1]])continue;++eligible;
   if(argc==4&&string(argv[3])=="literal"){
    for(auto x:e.f)cout<<hex<<x<<" ";
    for(int j=1;j<32;j++)cout<<unsigned(e.c[j])<<" ";
    cout<<endl;continue;
   }
   auto m=unmatched(e);
   if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   auto c=demand(e);
   if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;
   ++cuts;raise(T[m],c);
  }
  cerr<<"shape "<<s<<" endpoint "<<E.size()<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cuts<<endl;
 }
 vector<pair<F,C>> Q(T.begin(),T.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[2]);
 for(auto const&[f,c]:Q){
  for(U x:f.b)out<<hex<<x<<" ";
  for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";
  out<<endl;
 }
 cerr<<"DONE literal targets "<<Q.size()<<endl;
}

#endif
