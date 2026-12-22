#define EDGE_OVERLAP_ALL_LIBRARY
#include "EDGE-OVERLAP-SMALL-ALL.cpp"
End graftTwo(End const&e,int marks,Part const&v){
 End a;a.u=e.u;a.v=e.v;
 for(int m=1;m<32;m++)a.c[m]=product[e.c[m]][v.c[insert(marks,m)]];
 int pal[4]{0,2,1,3};
 for(int w=0;w<16;w++)for(U S=e.f[w];S;S&=S-1){
  int z=64*w+countr_zero(S),q=0;
  for(int i=0;i<5;i++)q|=pal[z>>(2*i)&3]<<(2*i);
  for(U b=v.f;b;b&=b-1){
   int y=q^packed(marks,countr_zero(b),false),r=flip6(y);
   a.f[y>>6]|=1ull<<(y&63);a.f[r>>6]|=1ull<<(r&63);
  }
 }
 return a;
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;initC();ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 auto list=P[3];sort(list.begin(),list.end(),[](auto const&a,auto const&b){
  int x=popcount(a.f),y=popcount(b.f);return x==y?a.f<b.f:x<y;
 });
 vector<Part> low;
 for(auto const&t:list)if(none_of(low.begin(),low.end(),[&](auto const&q){return !(q.f&~t.f);}))low.push_back({t.f,{}});
 vector<vector<Part>> refinements(low.size());
 for(auto const&t:list){
  auto it=find_if(low.rbegin(),low.rend(),[&](auto const&q){return !(q.f&~t.f);});
  if(it==low.rend())return 4;
  for(int m=0;m<8;m++)it->c[m]=mergeC[it->c[m]][t.c[m]];
  refinements[low.rend()-it-1].push_back(t);
 }
 cerr<<"middle support3 exact "<<list.size()<<" stencils "<<low.size()<<endl;
 if(argc==4&&string(argv[3])=="cohorts"){
  vector<pair<U,U>> C;
  for(int j=0;j<low.size();j++)for(auto const&p:refinements[j])C.emplace_back(p.f,low[j].f);
  sort(C.begin(),C.end());
  for(auto [p,q]:C)cout<<hex<<p<<" "<<q<<endl;
  cout<<"END"<<endl;
  for(auto const&x:low){cout<<hex<<x.f;for(int m=0;m<8;m++)cout<<" "<<unsigned(x.c[m]);cout<<endl;}
  return 0;
 }
 if(argc==4&&string(argv[3])=="literal"){
  for(int leftMask:{3,7}){
   auto end=endpoints(leftMask);
   for(int i=0;i<int(end.size());i+=757)for(int z:{7,13,25,35,52})for(int j=0;j<P[3].size();j+=9){
    auto p=graftTwo(end[i],z,P[3][j]);
    cout<<dec<<leftMask<<" "<<i<<" "<<z<<" "<<j;
    for(U x:p.f)cout<<" "<<hex<<x;
    for(int k=1;k<32;k++)cout<<" "<<hex<<unsigned(p.c[k]);
    cout<<endl;
   }
  }
  return 0;
 }
 vector<Perm>all;Perm p{0,1,2,3,4,5};do{all.push_back(p);}while(next_permutation(p.begin(),p.end()));
 array<Shape,2> shape{Shape{3,60},{7,56}};
 ofstream out(argv[2]);uint64_t rawN=0,gates=0,disj=0,fails=0,n=0,loGhost=0,act=0;
 for(int x=0;x<2;x++){
  auto a=shape[x];vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
  auto left=endpoints(a.first);vector<End> Ls[64];map<Key,vector<int>>groupsL[64];bool ready[64]{};
  for(int y=x;y<2;y++){
   set<tuple<int,int,int>> reps;
   for(auto const&p:all){
    auto b=rel(shape[y],p);

    for(int z=1;z<64;z++)if(popcount(unsigned(z))==3){
     auto g=tuple{b.first,b.second,z};
     for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}
     reps.insert(g);
    }
   }
   for(auto [b,c,z]:reps){
    ++n;
    if(!ready[z]){for(auto const&e:left)for(auto const&t:low)Ls[z].push_back(graftTwo(e,z,t));groupsL[z]=groups(Ls[z]);ready[z]=true;}
    auto R=endpoints(b);auto gr=groups(R);
    auto const&L=Ls[z];auto const&le=groupsL[z];
    uint64_t gate=0,ds=0,pass=0,nc=0,ac=0;
    for(auto const&[cap_left,I]:le)for(auto const&[cap_right,J]:gr){
     bool ok1=true;for(int i=0;i<6;i++)if(!ok[cap_left[i]][cap_right[i]]){ok1=false;break;}
     if(!ok1)continue;
     gate+=uint64_t(I.size())*J.size();
     for(int i:I)for(int j:J){
      auto const&u=L[i];auto const&v=R[j];
      if(match(u,v))continue;++ds;
      bool cuts=true;for(int m=1;m<32;m++)if(!ok[u.c[m]][v.c[m]]){cuts=false;break;}
      if(!cuts)continue;
      ++nc;
      for(auto const& t:refinements[i%low.size()]){
       ++ac;auto F=graftTwo(left[i/low.size()],z,t);
       if(match(F,v))continue;
       bool able=true;for(int m=1;m<32;m++)if(!ok[F.c[m]][v.c[m]]){able=false;break;}
       if(!able)continue;
       if(++pass<=1000)out<<x<<" "<<y<<" "<<b<<" "<<c<<" "<<z<<" "<<hex<<F.u<<" "<<F.v<<" "<<v.u<<" "<<v.v<<" "<<t.f<<dec<<endl;
      }

     }
    }
    uint64_t raw=uint64_t(L.size())*R.size();rawN+=raw;gates+=gate;disj+=ds;loGhost+=nc;act+=ac;fails+=pass;
    cerr<<"PAIR "<<x<<y<<" "<<b<<" "<<c<<" twig "<<z<<" raw "<<raw<<" singleton "<<gate<<" disj "<<ds<<" coarse "<<nc<<" literal "<<ac<<" full "<<pass<<endl;
   }
  }
 }
 cerr<<"DONE shapes "<<n<<" raw "<<rawN<<" singleton "<<gates<<" disj "<<disj<<" coarse "<<loGhost<<" literal "<<act<<" full "<<fails<<endl;
}
