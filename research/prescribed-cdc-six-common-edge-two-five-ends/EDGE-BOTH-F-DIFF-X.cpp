#define EDGE_OVERLAP_D_LIBRARY
#include "EDGE-OVERLAP-D-ORDER.cpp"
#define EDGE_FIVE_TWO_C_REFINING
#include "EDGE-FIVE-TWO-C-RICH-TARGET.cpp"

struct Role{
 int miss, small, support;
 array<int,16> ext{};
 array<int,256> flux{};
 vector<Part> opts;
 Role(int a,int b):miss(a),small(b),support(63^(1<<a)){
  if(popcount(unsigned(small))==2)opts=P[2];
  else{Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));opts.push_back(mono);}
  int lab[5],c=0;
  for(int j=0;j<6;j++)if(j!=a)lab[c++]=j;
  if(lab[4]!=5)abort();
  for(int m=0;m<16;m++)for(int i=0;i<4;i++)ext[m]|=(m>>i&1)<<lab[i];
  static int pal[]{0,3,1,2};
  for(int q=0;q<256;q++){
    int p=q>>4,v=q&15,z=0;
    for(int i=0;i<4;i++)z|=pal[2*(p>>i&1)+(v>>i&1)]<<(2*lab[i]);
    flux[q]=z;
  }
 }
 End finish(F f,C c,Part const&smallP){
  End e;for(int m=1;m<32;m++)e.c[m]=product[smallP.c[insert(small,m)]][get(c,insert(support,m))];
  each(f,[&](int q){
   int z=flux[q];
   for(U d=smallP.f;d;d&=d-1){
    int y=z^packed(small,countr_zero(d),true),w=flip6(y);
    e.f[y>>6]|=1ull<<(y&63);e.f[w>>6]|=1ull<<(w&63);
   }
  });
  return e;
 }
 F unmatched(End const&e,Part const&p){
  F f;int s[4],cn=0;
  for(U t=p.f;t;t&=t-1)s[cn++]=packed(small,countr_zero(t),true);
  for(int q=0;q<256;q++){
   bool hit=false;
   for(int i=0;i<cn;i++){int z=flux[q]^s[i];hit|=e.f[z>>6]>>(z&63)&1;}
   if(!hit)f.set(q);
  }
  F t=tr(f,tau);for(int j=0;j<4;j++)f.b[j]&=t.b[j];return f;
 }
 C demand(End const&e,Part const&p){
  C c;
  for(int m=0;m<16;m++){
   unsigned bits=0;int x=ext[m],y=x|(1<<miss);
   for(int a=0;a<=4;a++)for(int b=0;b<=4;b++)if(abs(a-b)<=1){
    int d=idC(pt(a,b));
    if((!x||ok[product[d][p.c[insert(small,x)]]][e.c[x]])&&ok[product[d][p.c[insert(small,y)]]][e.c[y]])bits|=pt(4-a,4-b);
   }
   c.a[m]=idC(canonC(bits));
  }
  return c;
 }
 vector<int> stab(int labels){
  vector<int> p;
  for(int i=0;i<120;i++){
   bool fix=true;
   for(int j=0;j<5;j++)if((insert(support,labels)>>j&1)&&pm[i][1<<j]!=(1<<j))fix=false;
   if(fix)p.push_back(i);
  }
  return p;
 }
 vector<End> read(char*path,bool includeV,int labels,bool trim){
  ifstream f(path);F g;C c;vector<End>E;auto S=trim?stab(labels):vector<int>{};
  while(f>>hex>>g.b[0]>>g.b[1]>>g.b[2]>>g.b[3]){
   for(int j=0;j<16;j++){int r;f>>r;c.a[j]=r;}
   if(support!=63 && (::support(g)!=31 || hats(g) || (!includeV && rich(g))))continue;
   unordered_set<F,Hash>seen;
   for(int p=0;p<120;p++){
    auto h=tr(g,pl[p]);if(!seen.insert(h).second)continue;
    for(int q:S)seen.insert(tr(h,pl[q]));
    for(auto const&t:opts){
     auto a=finish(h,cp(c,p),t);a.u=h.b[0];a.v=t.f;E.push_back(move(a));
    }
   }
  }
  return E;
 }
};
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;init();initC();initScalar();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 if(P[2].size()!=3)return 3;
 ofstream out(argv[3]);unordered_map<F,C,Hash>outT;
 bool r=string(argv[4])=="rich";
 for(auto [y,x,t]:{array{0,1,0},array{1,1,2},array{2,2,1},array{3,2,3}}){
  if(argc==6 && atoi(argv[5])!=y)continue;
  Role A(0,3),B(x,(1<<x)|(1<<t));int labels=A.small|B.small;
  if(r){
   for(int side:{0,1}){
    Role &known=side?A:B,&unknown=side?B:A;
    auto O=known.read(argv[2],true,labels,true);
    size_t eligible=0,H=0,V=0,cut=0,scalar=0;
    int m=1<<unknown.miss, absent=idC(pt(0,1));
    for(auto const&e:O)for(auto const&t:unknown.opts){
     if(!ok[product[t.c[insert(unknown.small,m)]][absent]][e.c[m]])continue;++eligible;
     auto f=unknown.unmatched(e,t);if(!rich(f))continue;
     H+=bool(hats(f));V+=bool(cabs(f));
     auto c=unknown.demand(e,t);if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;++cut;
     if(!enough(c,f))continue;++scalar;raise(outT[f],c);
    }
    cerr<<"SHAPE "<<y<<" unknown "<<side<<" opponent "<<O.size()<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cut<<" scalar "<<scalar<<endl;
   }
  }else{
   auto L=A.read(argv[2],false,labels,true),R=B.read(argv[2],false,labels,false);auto LG=groups(L),RG=groups(R);
   uint64_t eligible=0,col=0,full=0;
   for(auto const&[a,I]:LG)for(auto const&[b,J]:RG){
    bool pass=true;for(int i=0;i<6;i++)if(!ok[a[i]][b[i]]){pass=false;break;}
    if(!pass)continue;eligible+=uint64_t(I.size())*J.size();
    for(int i:I)for(int j:J){
     auto const&x=L[i];auto const&z=R[j];if(match(x,z))continue;++col;
     bool all=true;for(int m=1;m<32;m++)if(!ok[x.c[m]][z.c[m]]){all=false;break;}
     if(all&&++full<=1000)out<<y<<" "<<i<<" "<<j<<" "<<hex<<x.u<<" "<<x.v<<" "<<z.u<<" "<<z.v<<dec<<endl;
    }
   }
   cerr<<"DONE thin shape "<<y<<" left "<<L.size()<<" right "<<R.size()<<" raw "<<uint64_t(L.size())*R.size()<<" singleton "<<eligible<<" disjoint "<<col<<" full "<<full<<endl;
  }
 }
 if(r){
  vector<pair<F,C>>Q(outT.begin(),outT.end());sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});
  for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
  cerr<<"DONE rich "<<Q.size()<<" literal targets"<<endl;
 }
}
