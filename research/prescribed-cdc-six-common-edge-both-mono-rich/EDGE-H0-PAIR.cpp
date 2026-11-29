#define HTARGET_LIBRARY
#include "HTARGET555.cpp"

struct Mine {
 F f; C c;
 U same=0,diff=0,shear=0;
 uint8_t priv[2]{};
};
int mono0,mono1;
int twist(int r){return r==1?3:r==3?1:r;}
Mine project(F f,C c){
 Mine m{f,c};
 each(f,[&](int z){
  unsigned p=z>>4,v=z&15;
  p|=(popcount(p)&1)<<4;v|=(1^(popcount(v)&1))<<4;
  int priv=2*(p>>4)+(v>>4),w=0,r=0;
  for(int i=0;i<3;i++){
   int q=2*(p>>i&1)+(v>>i&1);
   w|=q<<(2*i);r|=twist(q)<<(2*i);
  }
  if(priv==3)m.same|=1ull<<w;
  if(priv==1){m.diff|=1ull<<w;m.shear|=1ull<<r;}
 });
 m.priv[0]=product[get(c,16)][mono0];
 m.priv[1]=product[get(c,16)][mono1];
 return m;
}
int badcut(Mine const&A,Mine const&B){
 for(int m=1;m<32;m++){
  int left=product[get(A.c,m&15)][(m&16)?mono1:mono0];
  int right=product[get(B.c,m)][mono0];
  if(!ok[left][right])return m;
 }
 return 0;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();initC();mono0=idC(pt(0,1));mono1=idC(pt(1,0));
 int mid=idC(pt(1,1));
 vector<Mine> data;
 vector<vector<int>> orbits;
 vector<int> fix;
 for(int p=0;p<120;p++)if(pm[p][16]==16)fix.push_back(p);
 if(fix.size()!=24)return 3;
 ifstream in(argv[1]);F f;C c;
 int ignoredA,ignoredB;
 while(in>>dec>>ignoredA>>ignoredB>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int i=0;i<16;i++){int d;in>>d;c.a[i]=d;}
  if(support(f)!=31||!hats(f))return 5;
  unordered_map<F,int,Hash> im;
  for(int p=0;p<120;p++){
   if(pm[p][1]!=16)continue;
   auto g=tr(f,pl[p]);
   if(im.contains(g))continue;
   auto m=project(g,cp(c,p));
   if(!ok[mid][m.priv[0]])continue;
   if(!m.same||!m.diff)return 4;
   im.emplace(g,data.size());data.push_back(m);
  }
  unordered_set<int> seen;
  for(auto [g,id]:im){
   if(seen.contains(id))continue;
   vector<int> o;
   for(int p:fix){
    int k=im.at(tr(g,pl[p]));
    if(seen.insert(k).second)o.push_back(k);
   }
   orbits.push_back(move(o));
  }
 }
 cerr<<"literal robust-private arms "<<data.size()<<" orbit reps "<<orbits.size()<<endl;
 ofstream out(argv[2]);
 uint64_t raw=0,maskfail=0,remaining=0;
 for(int i=0;i<orbits.size();i++) {
  auto const&A=data[orbits[i][0]];
  for(int j=0;j<=i;j++)for(int z:orbits[j]){
   auto const&B=data[z];raw++;
   if((A.same&B.same)||(A.diff&B.shear))continue;
   ++maskfail;
   int m=badcut(A,B);
   if(!m)++remaining;
   for(auto q:A.f.b)out<<hex<<q<<" ";
   for(auto q:B.f.b)out<<hex<<q<<" ";
   for(unsigned q:A.c.a)out<<hex<<q<<" ";
   for(unsigned q:B.c.a)out<<hex<<q<<" ";
   out<<dec<<m<<endl;
  }
  if(i%1000==0)cerr<<"i "<<i<<" raw "<<raw<<" fail "<<maskfail<<" possible "<<remaining<<endl;
 }
 cerr<<"DONE raw "<<raw<<" fail "<<maskfail<<" possible "<<remaining<<endl;
}
