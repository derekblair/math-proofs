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
 if(argc!=4&&argc!=5)return 2;initC();ifstream in(argv[1]);int k; U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 if(P[2].size()!=3||P[3].size()!=58||P[4].size()!=9011)return 3;
 int side=atoi(argv[3]);if(side!=1&&side!=2)return 4;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));P[1].push_back(mono);
 if(argc==5&&string(argv[4])=="literal"){
  for(int leftMask:{3,7}){
   auto end=endpoints(leftMask);
   for(int i=0;i<int(end.size());i+=211)for(int z=1;z<64;z++)if(popcount(unsigned(z))==side){
    for(int j=0;j<P[side].size();j++){
     auto p=graftTwo(end[i],z,P[side][j]);
     cout<<dec<<leftMask<<" "<<i<<" "<<z<<" "<<j;
     for(U x:p.f)cout<<" "<<hex<<x;
     for(int k=1;k<32;k++)cout<<" "<<hex<<unsigned(p.c[k]);
     cout<<endl;
    }
   }
  }
  return 0;
 }
 vector<Perm>all;Perm p{0,1,2,3,4,5};do{all.push_back(p);}while(next_permutation(p.begin(),p.end()));
 array<Shape,2> shape{Shape{3,60},{7,56}};
 ofstream out(argv[2]);uint64_t rawN=0,gates=0,disj=0,fails=0,n=0;
 for(int x=0;x<2;x++){
  auto a=shape[x];vector<Perm>aut;for(auto const&p:all)if(rel(a,p)==a)aut.push_back(p);
  auto left=endpoints(a.first);vector<End> Ls[64];map<Key,vector<int>>groupsL[64];bool ready[64]{};
  for(int y=x;y<2;y++){
   set<tuple<int,int,int>> reps;
   for(auto const&p:all){
    auto b=rel(shape[y],p);
    if(b==a)continue;
    for(int z=1;z<64;z++)if(popcount(unsigned(z))==side){
     auto g=tuple{b.first,b.second,z};
     for(auto const&q:aut){auto bq=rel(b,q);g=min(g,tuple{bq.first,bq.second,ren(z,q)});}
     reps.insert(g);
    }
   }
   for(auto [b,c,z]:reps){
    ++n;
    if(!ready[z]){for(auto const&e:left)for(auto const&t:P[side])Ls[z].push_back(graftTwo(e,z,t));groupsL[z]=groups(Ls[z]);ready[z]=true;}
    auto R=endpoints(b);auto gr=groups(R);
    auto const&L=Ls[z];auto const&le=groupsL[z];
    uint64_t gate=0,ds=0,pass=0;
    for(auto const&[cap_left,I]:le)for(auto const&[cap_right,J]:gr){
     bool ok1=true;for(int i=0;i<6;i++)if(!ok[cap_left[i]][cap_right[i]]){ok1=false;break;}
     if(!ok1)continue;
     gate+=uint64_t(I.size())*J.size();
     for(int i:I)for(int j:J){
      auto const&u=L[i];auto const&v=R[j];
      if(match(u,v))continue;++ds;
      bool cuts=true;for(int m=1;m<32;m++)if(!ok[u.c[m]][v.c[m]]){cuts=false;break;}
      if(!cuts)continue;
      if(++pass<=1000)out<<x<<" "<<y<<" "<<b<<" "<<c<<" "<<z<<" "<<hex<<u.u<<" "<<u.v<<" "<<v.u<<" "<<v.v<<dec<<endl;
     }
    }
    uint64_t raw=uint64_t(L.size())*R.size();rawN+=raw;gates+=gate;disj+=ds;fails+=pass;
    cerr<<"PAIR "<<x<<y<<" "<<b<<" "<<c<<(side==1?" mono ":" twig ")<<(side==1?countr_zero(unsigned(z)):z)<<" raw "<<raw<<" singleton "<<gate<<" disj "<<ds<<" full "<<pass<<endl;
   }
  }
 }
 cerr<<"DONE shapes "<<n<<" raw "<<rawN<<" singleton "<<gates<<" disj "<<disj<<" full "<<fails<<endl;
}
