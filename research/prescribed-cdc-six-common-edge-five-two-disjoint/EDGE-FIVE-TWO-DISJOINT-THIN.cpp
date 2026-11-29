#define EDGE_OVERLAP_LIBRARY
#include "EDGE-OVERLAP-ONE.cpp"

End compile5_2(F f,C c,Part const&small){
 End e;for(int m=1;m<32;m++)e.c[m]=product[small.c[m&3]][get(c,m>>1)];
 static int pal[]{0,3,1,2};
 each(f,[&](int q){
  int p=q>>4,v=q&15,z=0;
  for(int j=0;j<4;j++)z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1));
  for(U d=small.f;d;d&=d-1){
   int y=z^packed(3,countr_zero(d),true),w=flip6(y);
   e.f[y>>6]|=1ull<<(y&63);e.f[w>>6]|=1ull<<(w&63);
  }
 });
 return e;
}
int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;init();initC();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};
  for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}
  P[k].push_back(p);
 }
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 ofstream out(argv[3]);
 for(int s:{3,5,6,12,7,13}){
  if(argc==5&&atoi(argv[4])!=s)continue;
  auto R=endpoints(s);auto RG=groups(R);
  ifstream f(argv[2]);F g;C c;vector<int>S;
  for(int p=0;p<120;p++)if(pm[p][1]==1&&pm[p][s>>1]==(s>>1))S.push_back(p);
  vector<End>L;
  while(f>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
   for(int j=0;j<16;j++){int r;f>>r;c.a[j]=r;}
   if(support(g)!=31||rich(g))continue;
   unordered_set<F,Hash> seen;
   for(int p=0;p<120;p++){
    auto h=tr(g,pl[p]);if(!seen.insert(h).second)continue;
    for(int q:S)seen.insert(tr(h,pl[q]));
    for(auto const&t:P[2]){
     auto e=compile5_2(h,cp(c,p),t);
     e.u=h.b[0];e.v=t.f;L.push_back(e);
    }
   }
  }
  auto LG=groups(L);
  size_t eligible=0,col=0,full=0;
  for(auto const&[a,A]:LG)for(auto const&[b,B]:RG){
   bool cut=true;for(int i=0;i<6;i++)if(!ok[a[i]][b[i]]){cut=false;break;}
   if(!cut)continue;eligible+=uint64_t(A.size())*B.size();
   for(int i:A)for(int j:B){
    auto const&x=L[i];auto const&y=R[j];
    if(match(x,y))continue;++col;
    for(int m=1;m<32;m++)if(!ok[x.c[m]][y.c[m]]){cut=false;break;}
    if(!cut)continue;
    if(++full<=1000)out<<s<<" "<<i<<" "<<j<<" "<<hex<<x.u<<" "<<x.v<<" "<<y.u<<" "<<y.v<<dec<<endl;
   }
  }
  cerr<<"DONE "<<s<<" group "<<S.size()<<" left "<<L.size()<<" right "<<R.size()<<" raw "<<uint64_t(L.size())*R.size()<<" singleton "<<eligible<<" disjoint "<<col<<" full "<<full<<endl;
 }
}
