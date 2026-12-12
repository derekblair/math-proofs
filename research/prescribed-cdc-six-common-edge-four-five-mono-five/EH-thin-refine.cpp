#define EH_FRONT_ONLY
#include "EH-thin-front.cpp"
int main(int argc,char**argv){
 if(argc!=6)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}
  P[k].push_back(p);
 }
 auto p4=P[4];vector<Part> same;
 for(auto p:p4)if(canThree(p))same.push_back(p);
 map<pair<int,U>,vector<Part>> own;
 for(int o:{0,1})for(auto a: o?p4:same){
  static auto all=capMin4(p4),solo=capMin4(same);
  auto const& B=o?all:solo;
  auto i=find_if(B.begin(),B.end(),[&](Part b){return !(b.f&~a.f);});
  if(i==B.end())return 4;own[{o,i->f}].push_back(a);
 }
 vector<F>L;F ff;C c;unordered_map<F,int,Hash> ids;ifstream min(argv[2]);
 while(min>>hex>>ff.b[0]>>ff.b[1]>>ff.b[2]>>ff.b[3]){ids.emplace(ff,L.size());L.push_back(ff);}
 if(L.size()!=17595)return 5;
 vector<int>I;for(int i=0;i<L.size();i++)I.push_back(i);
 sort(I.begin(),I.end(),[&](int i,int j){return pair{-L[i].size(),i}<pair{-L[j].size(),j};});
 ifstream co(argv[3]);int shape;U p,g,t;
 map<tuple<int,int>,map<U,vector<Raw>>> G;vector<bool>wanted(L.size());
 while(co>>dec>>shape>>hex>>p>>g>>t){
  if((shape!=15&&shape!=79&&shape!=94)||g>=L.size()||t||!own.contains({shape/64,p}))return 6;
  for(U&x:ff.b)if(!(co>>x))return 6;
  for(auto&x:c.a){int j;if(!(co>>j)||j<1||j>=18)return 6;x=j;}
  G[{shape,int(g)}][p].push_back({ff,c});wanted[g]=true;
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
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 int back[1024];fill(begin(back),end(back),-1);for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 ofstream ghosts(argv[5]);
 cout<<"owner thin canon "<<raw<<" links "<<links<<" targeted E/H rows "<<G.size()<<endl;
 for(int shape:{15,79,94}){
  int s=shape%64,om=shape/64,m5=63^(1<<om),cv[64][256];
  for(int r=0;r<64;r++)for(int q=0;q<256;q++){
   int z=phys5(q,om)^packed(s,r,true),x=z&3;
   cv[r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
  }
  uint64_t roots=0,triples=0,checks=0,disj=0,live=0;
  for(auto const&[tag,cases]:G){
   auto [tagsh,j]=tag;
   if(tagsh!=shape)continue;roots+=cases.size();
   for(auto const&[h,b]:C5[j]){
    array<F,64>A{};
    each(h,[&](int q){for(int i=0;i<64;i++){int z=cv[i][q];if(z>=0)A[i].set(z);}});
    for(auto const&[a,rows]:cases)for(auto const&u:own.at({om,a})){
     ++triples;F vis{};
     for(U p=u.f;p;p&=p-1)vis.add(A[countr_zero(p)]);
     bool need=false;C d;
     for(auto const&e:rows){
      ++checks;bool hit=false;for(int j=0;j<4;j++)hit|=bool(e.f.b[j]&vis.b[j]);if(hit)continue;++disj;
      if(!need){
       End R;for(int k=1;k<32;k++)R.c[k]=product[cap5(b,insert(m5,k))][u.c[insert(s,k)]];
       d=fast_demand(R,mono,1);need=true;
      }
      if(!meetGB(e.c,d))continue;
      if(++live<=50){
       ghosts<<dec<<shape<<" "<<hex<<u.f<<" ";for(U w:e.f.b)ghosts<<w<<" ";for(U w:h.b)ghosts<<w<<" ";ghosts<<endl;
      }
     }
    }
   }
  }
  cout<<"shape "<<shape<<" coarse owner roots "<<roots<<" known pairs "<<triples<<" true thin probes "<<checks<<" color disjoint "<<disj<<" final cuts "<<live<<endl;
 }
}
