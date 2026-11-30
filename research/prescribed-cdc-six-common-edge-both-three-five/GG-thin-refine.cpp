#define FG_TERMINAL_ONLY
#include "GG-thin-front.cpp"
int main(int argc,char**argv){
 if(argc!=6)return 2;init();initC();initGB();init_cut_lookup();

 auto p2=load(3,argv[1]),p3=load(3,argv[1]),entries=capMinK(p3,3);
 map<U,Part> two;
 for(auto const&p:entries)two.emplace(p.f,p);
 map<U,vector<Part>> own;
 for(auto const&a:p3){
  auto p=find_if(entries.begin(),entries.end(),[&](auto const&b){return !(b.f&~a.f);});
  if(p==entries.end())return 4;own[p->f].push_back(a);
 }
 vector<F>L;F ff;C c;unordered_map<F,int,Hash> ids;ifstream min(argv[2]);
 while(min>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){ids.emplace(ff,L.size());L.push_back(ff);}
 if(L.size()!=17595)return 5;
 vector<int>I;for(int i=0;i<L.size();i++)I.push_back(i);
 sort(I.begin(),I.end(),[&](int i,int j){return pair{-L[i].size(),i}<pair{-L[j].size(),j};});
 ifstream co(argv[3]);int sh;U p,g,t;
 map<tuple<int,int>,map<pair<U,U>,vector<Raw>>> G;vector<bool>wanted(L.size());
 while(co>>dec>>sh>>hex>>p>>g>>t){
  if(find(begin(shapeThin),end(shapeThin),sh)==end(shapeThin)||g>=L.size()||!two.contains(t)||!own.contains(p))return 6;
  for(U&x:ff.b)if(!(co>>x))return 6;
  for(auto&x:c.a){int j;if(!(co>>j)||j<1||j>=18)return 6;x=j;}
  G[{sh,int(g)}][{p,t}].push_back({ff,c});wanted[g]=true;
 }
 ifstream db(argv[4]);vector<unordered_map<F,C,Hash>> C5(L.size());uint64_t links=0,raw=0;
 while(db>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){
  for(auto&x:c.a){int j;if(!(db>>j)||j<1||j>=18)return 7;x=j;}
  if(support(ff)!=31||rich(ff))continue;++raw;
  auto i=find_if(I.begin(),I.end(),[&](int j){return subGB(L[j],ff);});
  if(i==I.end())return 8;
  for(int p=0;p<120;p++){
   int j=ids.at(tr(L[*i],pl[p]));if(!wanted[j])continue;++links;
   raise(C5[j][tr(ff,pl[p])],cp(c,p));
  }
 }

 ofstream ghosts(argv[5]);
 cout<<"owner thin canon "<<raw<<" links "<<links<<" targeted G/G rows "<<G.size()<<endl;
 for(int sh:shapeThin){
  int s=sh%64,om=sh/64,m5=63^(1<<om);
  auto cv=initMatch(s,om);
  uint64_t roots=0,triples=0,checks=0,disj=0,live=0;
  for(auto const&[tag,cases]:G){
   auto [tagsh,j]=tag;
   if(tagsh!=sh)continue;roots+=cases.size();
   for(auto const&[h,b]:C5[j]){
    array<array<F,16>,16>A{};
    each(h,[&](int q){for(int t=0;t<16;t++)for(int r=0;r<16;r++)for(int z:cv[t][r][q])if(z>=0)A[t][r].set(z);});
    for(auto const&[a,rows]:cases)for(auto const&u:own.at(a.first))for(auto const&t:own.at(a.second)){
     ++triples;F vis{};
     for(U r=t.f;r;r&=r-1)for(U p=u.f;p;p&=p-1)vis.add(A[countr_zero(r)][countr_zero(p)]);
     bool need=false;C d;
     for(auto const&e:rows){
      ++checks;bool hit=false;for(int j=0;j<4;j++)hit|=bool(e.f.b[j]&vis.b[j]);if(hit)continue;++disj;
      if(!need){
       End R;for(int k=1;k<32;k++)R.c[k]=product[cap5(b,insert(m5,k))][u.c[insert(s,k)]];
       d=fast_demand(R,t,7);need=true;
      }
      if(!meetGB(e.c,d))continue;
      if(++live<=50){
       ghosts<<dec<<sh<<" "<<hex<<u.f<<" ";for(U w:e.f.b)ghosts<<w<<" ";for(U w:h.b)ghosts<<w<<" ";ghosts<<endl;
      }
     }
    }
   }
  }
  cout<<"shape "<<sh<<" coarse owner roots "<<roots<<" known pairs "<<triples<<" true thin probes "<<checks<<" color disjoint "<<disj<<" final cuts "<<live<<endl;
 }
}
