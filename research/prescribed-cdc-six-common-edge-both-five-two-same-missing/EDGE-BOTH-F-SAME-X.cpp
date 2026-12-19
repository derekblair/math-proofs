#define EDGE_OVERLAP_D_LIBRARY
#include "EDGE-OVERLAP-D-ORDER.cpp"
#define EDGE_FIVE_TWO_C_REFINING
#include "EDGE-FIVE-TWO-C-RICH-TARGET.cpp"

End compile52(F f,C c,Part const&small,int support2){
 End e;for(int m=1;m<32;m++)e.c[m]=product[small.c[insert(support2,m)]][get(c,m>>1)];
 each(f,[&](int q){
  int z=phi[q];
  for(U d=small.f;d;d&=d-1){
   int y=z^packed(support2,countr_zero(d),true),w=flip6(y);
   e.f[y>>6]|=1ull<<(y&63);e.f[w>>6]|=1ull<<(w&63);
  }
 });
 return e;
}
vector<End> readends(char*file,Part const&twig,int mask,vector<int>conj){
 ifstream f(file);F g;C c;vector<End>E;
 while(f>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
  for(int j=0;j<16;j++){int r;f>>r;c.a[j]=r;}
  if(support(g)!=31||rich(g))continue;
  unordered_set<F,Hash>seen;
  for(int p=0;p<120;p++){
   auto h=tr(g,pl[p]);if(!seen.insert(h).second)continue;
   for(int q:conj)seen.insert(tr(h,pl[q]));
   auto a=compile52(h,cp(c,p),twig,mask);a.u=h.b[0];a.v=h.b[1];E.push_back(a);
  }
 }
 return E;
}
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initScalar();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 if(P[2].size()!=3 || P[2][1].f!=13)return 3;
 Part twig=P[2][1];
 static int pal[]{0,3,1,2};
 for(int q=0;q<256;q++){int p=q>>4,v=q&15,z=0;for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));phi[q]=z;}
 vector<int>S;
 for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][2]==2)S.push_back(p);
 auto O=readends(argv[2],twig,5,{});ofstream out(argv[3]);
 if(string(argv[4])=="rich"){
  unordered_map<F,C,Hash>T;size_t n=0,H=0,V=0,cut=0,scalar=0;int absent=idC(pt(0,1));
  for(auto const&e:O){
   if(!ok[product[twig.c[1]][absent]][e.c[1]])abort();++n;
   auto m=unmatched2(e,twig);if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   auto c=demand2(e,twig);if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;++cut;
   if(!enough(c,m))continue;++scalar;raise(T[m],c);
  }
  vector<pair<F,C>> Q(T.begin(),T.end());
  sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});
  for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
  cerr<<"DONE rich input "<<n<<" H "<<H<<" V "<<V<<" cuts "<<cut<<" scalar "<<scalar<<" targets "<<Q.size()<<endl;
  return 0;
 }
 auto A=readends(argv[2],twig,3,S);auto AG=groups(A),OG=groups(O);
 uint64_t eligible=0,col=0,full=0;
 for(auto const&[a,I]:AG)for(auto const&[b,J]:OG){
  bool cut=true;for(int i=0;i<6;i++)if(!ok[a[i]][b[i]]){cut=false;break;}
  if(!cut)continue;eligible+=uint64_t(I.size())*J.size();
  for(int i:I)for(int j:J){
   auto const&x=A[i];auto const&y=O[j];if(match(x,y))continue;++col;
   for(int m=1;m<32;m++)if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
   if(!cut){cut=true;continue;}
   if(++full<=1000)out<<i<<" "<<j<<" "<<hex<<x.u<<" "<<x.v<<" "<<y.u<<" "<<y.v<<dec<<endl;
  }
 }
 cerr<<"DONE thin group "<<S.size()<<" left "<<A.size()<<" right "<<O.size()<<" raw "<<uint64_t(A.size())*O.size()<<" singleton "<<eligible<<" disjoint "<<col<<" full "<<full<<endl;
}
