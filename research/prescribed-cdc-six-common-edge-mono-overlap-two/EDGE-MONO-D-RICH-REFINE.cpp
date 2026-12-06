#define EDGE_OVERLAP_D_LIBRARY
#include "EDGE-OVERLAP-D-ORDER.cpp"
#define EDGE_MONO_D_LIBRARY
#include "EDGE-MONO-D-RICH-TARGET.cpp"
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();initScalar();ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;in>>dec>>d;p.c[j]=d;}P[k].push_back(p);}
 exact4=P[4];lower();members.resize(P[4].size());
 for(int i=0;i<exact4.size();i++){auto a=exact4[i];auto it=find_if(P[4].rbegin(),P[4].rend(),[&](auto const&x){return !(x.f&~a.f);});if(it==P[4].rend())return 4;members[P[4].rend()-it-1].push_back(i);}
 init4fib();
 unordered_set<F,Hash>live;ifstream v0(argv[3]);F root;
 while(v0>>hex>>root.b[0]>>root.b[1]>>root.b[2]>>root.b[3])for(int p=0;p<120;p++)live.insert(tr(root,pl[p]));
 cerr<<"literal surviving upper roots "<<live.size()<<endl;
 int midpoint=idC(pt(1,1));unordered_map<F,C,Hash> T;
 for(auto [u,v]:{pair{15,51},pair{15,54}}){
  auto E0=overlapEnds(u,v);size_t viable=0,tested=0,eligible=0,H=0,V=0,cut=0,scalar=0;
  for(int i=0;i<E0.size();i++){
   if(!live.contains(unmatched(E0[i])))continue;++viable;
   for(auto const&e:expand({u,v},i)){
    ++tested;
    if(!ok[midpoint][e.c[1]])continue;++eligible;
    auto m=unmatched(e);if(!rich(m))continue;
    H+=bool(hats(m));V+=bool(cabs(m));
    auto c=demand(e);
    if(any_of(c.a.begin(),c.a.end(),[](int v){return v==0;}))continue;++cut;
    if(!enough(c,m))continue;++scalar;
    raise(T[m],c);
   }
  }
  cerr<<"shape "<<u<<" "<<v<<" lower "<<E0.size()<<" viable "<<viable<<" tested "<<tested<<" eligible "<<eligible<<" H "<<H<<" V "<<V<<" cuts "<<cut<<" scalar "<<scalar<<endl;
 }
 vector<pair<F,C>> Q(T.begin(),T.end());
 sort(Q.begin(),Q.end(),[](auto const&a,auto const&b){return a.first<b.first;});ofstream out(argv[2]);
 for(auto const&[f,c]:Q){for(U x:f.b)out<<hex<<x<<" ";for(int j=0;j<16;j++)out<<unsigned(c.a[j])<<" ";out<<endl;}
 cerr<<"DONE literal targets "<<Q.size()<<endl;
}
