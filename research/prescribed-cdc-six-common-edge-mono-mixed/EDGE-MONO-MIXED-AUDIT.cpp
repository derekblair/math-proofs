#define EDGE_SMALL_LIBRARY
#include "EDGE-SMALL-AUDIT.cpp"

End mono(F f,C c){
 End e;int mo0=idC(pt(0,1)),mo1=idC(pt(1,0));
 for(int m=1;m<32;m++)e.c[m]=product[(m&1)?mo1:mo0][get(c,m>>1)];
 static int pal[]{0,3,1,2};
 each(f,[&](int q){
  int p=q>>4,v=q&15,z=2;
  for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));
  int w=flip6(z);e.f[z>>6]|=1ull<<(z&63);e.f[w>>6]|=1ull<<(w&63);
 });
 return e;
}
int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;init();initC();
 ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(argc==5&&string(argv[4])=="literal"){
  ifstream peek(argv[2]);F g;C c;
  size_t n=0;
  while(peek>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
   for(int j=0;j<16;j++){int r;peek>>r;c.a[j]=r;}
   if(n++%59)continue;
   auto e=mono(g,c);
   for(U x:g.b)cout<<hex<<x<<" ";
   for(unsigned x:c.a)cout<<hex<<x<<" ";
   for(U x:e.f)cout<<hex<<x<<" ";
   for(int m=1;m<32;m++)cout<<hex<<unsigned(e.c[m])<<" ";
   cout<<endl;
  }
  return 0;
 }
 ofstream out(argv[3]);
 int midpoint=idC(pt(1,1));
 // x=0. The x-in-two-arm case is trivial by scalar cut classification.
 for(int s:{6,7}){
  auto opposite=endpoints(s);
  size_t rawOpp=opposite.size();
  erase_if(opposite,[&](auto const&e){return !ok[midpoint][e.c[1]];});
  ifstream tab(argv[2]);F g;C c;vector<int> G;
  for(int p=0;p<120;p++)if(pm[p][s>>1]==(s>>1))G.push_back(p);
  size_t raw=0,gate=0,disj=0,full=0,clusters=0;
  while(tab>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
   for(int j=0;j<16;j++){int r;tab>>r;c.a[j]=r;}
   if(support(g)!=31||rich(g))continue;
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto q=tr(g,pl[p]);if(!seen.insert(q).second)continue;
    for(int r:G)seen.insert(tr(q,pl[r]));
    ++clusters;
    auto a=mono(q,cp(c,p));
    for(auto const&b:opposite){
     ++raw;
     bool cut=true; for(int i:{2,4,8,16,31})if(!ok[a.c[i]][b.c[i]]){cut=false;break;}
     if(!cut)continue;++gate;
     if(match(a,b))continue;++disj;
     for(int i=1;i<32;i++)if(!ok[a.c[i]][b.c[i]]){cut=false;break;}
     if(!cut)continue;++full;
     if(full<=1000){
      out<<s<<" ";
      for(U w:q.b)out<<hex<<w<<" ";
      out<<b.u<<" "<<b.v<<dec<<endl;
     }
    }
   }
  }
  cerr<<"DONE s "<<s<<" orbit "<<G.size()<<" clusters "<<clusters<<" opposite "<<rawOpp<<" private-pass "<<opposite.size()<<" pairs "<<raw<<" singleton gate "<<gate<<" color disj "<<disj<<" full cuts "<<full<<endl;
 }
}
