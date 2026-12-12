#define EDGE_EF_LIBRARY
#include "EDGE-E-F.cpp"

int main(int argc,char**argv){
 if(argc!=3)return 2;init();initC();initScalar();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 ifstream r(argv[2]);F g;C c;size_t n=0,w=0;
 const array<array<int,4>,6> v{{{0,1,1,3},{0,1,1,6},{0,3,1,3},{0,3,1,6},{0,3,2,6},{0,3,2,12}}};
 while(r>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
  for(int j=0;j<16;j++){int x;r>>x;c.a[j]=x;}
  if(support(g)!=31||n++%353)continue;
  auto b=v[w%v.size()];if(w%2)swap(b[0],b[2]),swap(b[1],b[3]);
  Role a(b[0],b[1]),t(b[2],b[3]);
  g=tr(g,pl[w%120]);c=cp(c,w%120);
  auto x=a.opts[w%a.opts.size()],y=t.opts[(w/2)%t.opts.size()];
  auto e=a.finish(g,c,x);
  auto z=t.unmatched(e,y);auto d=t.demand(e,y);
  cout<<hex<<a.miss<<" "<<a.small<<" "<<t.miss<<" "<<t.small<<" ";
  for(U v:g.b)cout<<v<<" ";for(int j=0;j<16;j++)cout<<unsigned(c.a[j])<<" ";
  cout<<x.f<<" ";for(int j=0;j<4;j++)cout<<unsigned(x.c[j])<<" ";
  for(U v:e.f)cout<<v<<" ";for(int j=1;j<32;j++)cout<<unsigned(e.c[j])<<" ";
  cout<<y.f<<" ";for(int j=0;j<4;j++)cout<<unsigned(y.c[j])<<" ";
  for(U v:z.b)cout<<v<<" ";for(int j=0;j<16;j++)cout<<unsigned(d.a[j])<< (j==15?"\n":" ");
  ++w;
 }
 cerr<<"literal controls "<<w<<endl;
}
