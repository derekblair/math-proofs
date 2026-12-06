#define EH_FRONT_ONLY
#define FG_FRONT_ONLY
#include "EH-thin-front.cpp"
vector<Part> load(int k,char const*path){
 ifstream in(path);int w;U f;vector<Part> out;
 while(in>>dec>>w>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<w);j++){int d;if(!(in>>dec>>d))abort();p.c[j]=d;}
  if(w==k)out.push_back(p);
 }
 return out;
}
constexpr int shape[12]{7,11,25,71,75,78,90,203,206,217,218,248};
constexpr int shapeThin[10]{7,11,25,71,75,78,90,206,218,248};
using Match=array<array<array<array<int,2>,256>,16>,16>;
Match initMatch(int s,int omit){
 int back[1024];fill(begin(back),end(back),-1);
 for(int q=0;q<256;q++)back[phys5(q,0)]=q;
 Match cv;
 for(int t=0;t<16;t++)for(int r=0;r<16;r++)for(int q=0;q<256;q++){
  int z=phys5(q,omit)^packed(s,r,true),a=packed(7,t,true);
  cv[t][r][q]={back[z^a],back[flip6(z)^a]};
 }
 return cv;
}

#ifndef FG_TERMINAL_ONLY
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initGB();init_cut_lookup();
 auto P2=load(3,argv[1]),P3=load(3,argv[1]),P=capMinK(P3,3);
 if(P2.size()!=58||P3.size()!=58||P.size()!=6)return 3;
 P2=P;
 vector<Raw> W;ifstream min(argv[2]),cap(argv[3]);F u;C c;
 while(min>>hex>>u.b[0]>>u.b[1]>>u.b[2]>>u.b[3]){
  for(auto &z:c.a){int d;if(!(cap>>d)||d<1||d>=18)return 5;z=d;}
  W.push_back({u,c});
 }
 StencilTrie T(argv[2]);if(any_of(T.F0.begin(),T.F0.end(),[](F f){return f.size()<16;}))return 9;
 unordered_map<F,bool,Hash>M;
 ofstream out(argv[4]);
 for(int tag:shapeThin){
  int s=tag%64,om=tag/64,H=63^(1<<om);
  auto cv=initMatch(s,om);
  uint64_t total=0,tri=0,gate=0,checks=0;
  for(int i=0;i<W.size();i++){
   auto const&g=W[i];array<array<F,16>,16> atom{};
   each(g.f,[&](int q){for(int t=0;t<16;t++)for(int r=0;r<16;r++)for(int p:cv[t][r][q])if(p>=0)atom[t][r].set(p);});
   for(auto a:P2)for(auto b:P){
    ++total;F vis;
    for(U v=a.f;v;v&=v-1)for(U w=b.f;w;w&=w-1)vis.add(atom[countr_zero(v)][countr_zero(w)]);
    F m=tr(vis,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|vis.b[j]);
    if(m.size()<16)continue;
    auto [it,fresh]=M.emplace(m,false);
    if(fresh){
     it->second=T.hit(m);
     if(M.size()<8192||M.size()%8191==0){if(it->second!=T.literal(m))return 8;++checks;}
    }
    if(!it->second)continue;++tri;
    End R;for(int j=1;j<32;j++)R.c[j]=product[cap5(g.c,insert(H,j))][b.c[insert(s,j)]];
    auto d=fast_demand(R,a,7);
    if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;})||!enoughGB(d,m))continue;++gate;
    out<<dec<<tag<<" "<<hex<<b.f<<" "<<i<<" "<<a.f<<" ";
    for(U x:m.b)out<<x<<" ";for(auto q:d.a)out<<unsigned(q)<<" ";out<<"\n";
   }
  }
  cout<<"G/G shape "<<tag<<" coarse "<<total<<" trie necessary "<<tri<<" after cap and scalar "<<gate<<" distinct cumulative "<<M.size()<<" direct trie controls "<<checks<<endl;
 }
}

#endif
