#define BK455_LIBRARY
#include "bkc455.cpp"

struct Group{U lower;vector<pair<U,SmallCut>> exact;};
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;
 init();initC();initDemand();init355();
 ifstream raw(argv[1]),sm(argv[2]),rt(argv[3]);ofstream out(argv[4]);
 map<U,vector<pair<U,SmallCut>>> m;
 U f,g;int id;string s;
 while(sm>>hex>>f>>dec>>id>>hex>>g>>s){
  SmallCut c;for(int j=0;j<16;j++)c[j]=s[j]-'0';
  m[g].push_back({f,c});
 }
 vector<Group> groups;for(auto &[x,c]:m)groups.push_back({x,move(c)});
 F mask,a;C c;
 unordered_map<F,unordered_map<F,C,Hash>,Hash> allowedRoot;
 ofstream audit; if(argc==6)audit.open(argv[5]);
 size_t nl=0;
 while(rt>>hex>>mask.b[0]>>mask.b[1]>>mask.b[2]>>mask.b[3]>>a.b[0]>>a.b[1]>>a.b[2]>>a.b[3]){
  for(int j=0;j<16;j++){int q;rt>>q;c.a[j]=q;}
  for(int p=0;p<120;p++){
   F k=tr(mask,pl[p]),z=tr(a,pl[p]);C d=cp(c,p);
   raise(allowedRoot[k][z],d);
  }
  nl++;
 }
 cerr<<"oriented root forms "<<allowedRoot.size()<<" from "<<nl<<endl;
 vector<int> fix;int push[5][5][5]{};
 for(int p=0;p<120;p++){
  int y=0,t=0,u=0;
  for(;pm[p][1<<y]!=16;y++){}
  for(;pm[p][1<<t]!=4;t++){}
  for(;pm[p][1<<u]!=8;u++){}
  push[y][t][u]=p;
  if(y==4&&((t==2&&u==3)||(t==3&&u==2)))fix.push_back(p);
 }
 size_t rows=0,arm=0,probe=0,hit=0,fullColor=0,fullCut=0,rel=0;
 F q;C cx;
 while(raw>>hex>>q.b[0]>>q.b[1]>>q.b[2]>>q.b[3]){
  for(int j=0;j<16;j++){int i;raw>>i;cx.a[j]=i;}
  if(support(q)!=31||hats(q))continue;
  unordered_set<F,Hash> seen;
  for(int y=0;y<5;y++)for(int t=0;t<5;t++)for(int u=t+1;u<5;u++)if(y!=t&&y!=u){
   int p=push[y][t][u],cut=ub(get(cx,1<<y));
   F b=tr(q,pl[p]);if(seen.contains(b))continue;
   for(int v:fix)seen.insert(tr(b,pl[v]));
   arm++;
   C cb=cp(cx,p);
   auto bb=makeSl(b,1);
   F other;each(b,[&](int z){other.set(wB[z]);});
   array<F,256> sh{};bool prep=false;
   for(auto const&d:groups){
    bool yes=false;
    for(auto const& [f,c]:d.exact)if(cut+c[2]>=4){yes=true;break;}
    if(!yes)continue;
    auto z=allowed455(bb,d.lower);probe++;
    auto it=allowedRoot.find(z);if(it==allowedRoot.end())continue;
    hit++;
    for(auto const&[f,cs]:d.exact){
     if(cut+cs[2]<4)continue;
     auto real=allowed455(bb,f);
     for(auto const&[r,cr]:it->second){
      if(audit){
       for(U w:r.b)audit<<hex<<w<<" ";for(U w:b.b)audit<<w<<" ";
       audit<<f<<endl;
      }
      if(!subsets(r,real))continue;
      fullColor++;
      if(!meetsDemand(cr,needed455(cb,cs)))continue;
      fullCut++;
      if(!prep){for(int i=0;i<256;i++)sh[i]=trans(other,i);prep=true;}
      if(!relative455(r,sh,f))continue;
      rel++;
      if(rel<=1000){
       for(U k:r.b)out<<hex<<k<<" ";for(U k:b.b)out<<hex<<k<<" ";
       out<<f<<endl;
      }
     }
    }
   }
  }
  if(++rows%1000==0)cerr<<"input "<<rows<<" arm "<<arm<<" probes "<<probe<<" hits "<<hit<<" color "<<fullColor<<" cut "<<fullCut<<" relative "<<rel<<endl;
 }
 cerr<<"DONE input "<<rows<<" arm "<<arm<<" probes "<<probe<<" hits "<<hit<<" color "<<fullColor<<" cut "<<fullCut<<" relative "<<rel<<endl;
}
