#define EDGE_MONO_TARGET_LIBRARY
#include "EDGE-MONO-RICH-TARGET.cpp"
End opposite(F f,C c){
 End e;int mo0=idC(pt(0,1)),mo1=idC(pt(1,0));
 for(int m=1;m<32;m++){
  int mapped=(m&~3)|((m&1)<<1)|((m&2)>>1);
  e.c[m]=product[(mapped&1)?mo1:mo0][get(c,mapped>>1)];
 }
 static int pal[]{0,3,1,2};
 each(f,[&](int q){
  int p=q>>4,v=q&15,z=8;
  for(int j=0;j<4;j++){
   int index=j?j+1:0;
   z|=pal[2*(p>>j&1)+(v>>j&1)]<<(2*index);
  }
  int w=flip6(z);e.f[z>>6]|=1ull<<(z&63);e.f[w>>6]|=1ull<<(w&63);
 });
 return e;
}
int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;init();initC();
 string mode=argv[3];if(mode!="thin"&&mode!="vonly")return 2;
 int mid=idC(pt(1,1));
 ifstream in(argv[1]);F f;C c;
 vector<int> fix;for(int p=0;p<120;p++)if(pm[p][1]==1)fix.push_back(p);
 unordered_map<F,C,Hash> T;
 size_t n=0,eligible=0,H=0,V=0,cuts=0;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int q;in>>q;c.a[j]=q;}
  if(support(f)!=31)continue;
  if(mode=="thin"?rich(f):hats(f)||!cabs(f))continue;
  unordered_set<F,Hash> seen;
  for(int p=0;p<120;p++){
   auto g=tr(f,pl[p]);if(!seen.insert(g).second)continue;
   for(int q:fix)seen.insert(tr(g,pl[q]));
   ++n;
   auto e=opposite(g,cp(c,p));
   if(!ok[mid][e.c[1]])continue;++eligible;
   if(argc==5&&string(argv[4])=="literal"){
    for(auto x:e.f)cout<<hex<<x<<" ";
    for(int j=1;j<32;j++)cout<<unsigned(e.c[j])<<" ";
    cout<<endl;
    continue;
   }
   auto m=unmatched(e);if(!rich(m))continue;
   H+=bool(hats(m));V+=bool(cabs(m));
   auto r=demand(e);
   if(any_of(r.a.begin(),r.a.end(),[](int v){return v==0;}))continue;
   ++cuts;raise(T[m],r);
  }
 }
 vector<pair<F,C>> Q(T.begin(),T.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});
 ofstream out(argv[2]);
 for(auto const&[f,c]:Q){
  for(U x:f.b)out<<hex<<x<<" ";
  for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";
  out<<endl;
 }
 cerr<<"DONE mode "<<mode<<" orbit "<<n<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cuts<<" literal masks "<<Q.size()<<endl;
}
