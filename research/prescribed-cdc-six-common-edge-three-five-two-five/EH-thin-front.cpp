#define EH_TRIE_ONLY
#include "EG-diff-thin-screen.cpp"
#include "CutLookup.h"
int phys5(int q,int omit){
 int z=0,pos=0;static int P[4]{0,3,1,2};
 for(int j=0;j<5;j++)if(j!=omit){int v=2*(q>>(4+pos)&1)+(q>>pos&1);z|=P[v]<<(2*j);++pos;}
 return z;
}
int cap5(C c,int m){return m<16?c.a[m]:swapped[c.a[31^m]];}
vector<Part> capMin4(vector<Part> const& raw){
 vector<Part> A;
 for(auto a:raw)if(none_of(raw.begin(),raw.end(),[&](Part b){return a.f!=b.f&&!(b.f&~a.f);}))A.push_back({a.f,{}});
 sort(A.begin(),A.end(),[](Part a,Part b){return pair{-popcount(a.f),a.f}<pair{-popcount(b.f),b.f};});
 for(auto a:raw){
  auto i=find_if(A.begin(),A.end(),[&](Part b){return !(b.f&~a.f);});
  if(i==A.end())abort();
  for(int j=0;j<16;j++)i->c[j]=idC(canonC(masks[i->c[j]]|masks[a.c[j]]));
 }
 return A;
}
bool canThree(Part const&p){
 bool hit=false;eachPair(masks[p.c[1]],[&](int a,int b){hit|=a>=3;});return hit;
}
#ifndef EH_FRONT_ONLY
#ifndef FG_FRONT_ONLY
int main(int argc,char**argv){
 if(argc!=5)return 2;init();initC();initGB();init_cut_lookup();
 ifstream in(argv[1]);int k;U f;
 while(in>>dec>>k>>hex>>f){
  Part p{f,{}};for(int j=0;j<(1<<k);j++){int d;if(!(in>>dec>>d))return 3;p.c[j]=d;}
  P[k].push_back(p);
 }
 auto a=P[4];vector<Part> solo;for(auto p:a)if(canThree(p))solo.push_back(p);
 auto A=capMin4(a), B=capMin4(solo);
 if(A.size()!=201||B.size()!=54||solo.size()!=1612)return 4;
 vector<Raw> W;ifstream min(argv[2]),cap(argv[3]);F u;C c;
 while(min>>hex>>u.b[0]>>u.b[1]>>u.b[2]>>u.b[3]){
  for(auto &z:c.a){int d;if(!(cap>>d)||d<1||d>=18)return 5;z=d;}
  W.push_back({u,c});
 }
 StencilTrie T(argv[2]);unordered_map<F,bool,Hash>M;
 int back[1024];fill(begin(back),end(back),-1);for(int q=0;q<256;q++)back[phys5(q,0)|2]=q;
 Part mono{1,{}};mono.c[0]=idC(pt(0,1));mono.c[1]=idC(pt(1,0));
 ofstream out(argv[4]);
 for(auto [s,om]:{pair{15,0},pair{15,1},pair{30,1}}){
  int cv[64][256];for(int r=0;r<64;r++)for(int q=0;q<256;q++){
   int z=phys5(q,om)^packed(s,r,true),x=z&3;
   cv[r][q]=x==2?back[z]:x==3?back[flip6(z)]:-1;
  }
  uint64_t total=0,tri=0,gate=0,checks=0;
  for(int i=0;i<W.size();i++){
   auto const&g=W[i];array<F,64> atom{};
   each(g.f,[&](int q){for(int r=0;r<64;r++)if(cv[r][q]>=0)atom[r].set(cv[r][q]);});
   for(auto b:(om?A:B)){
    ++total;F vis;
    for(U w=b.f;w;w&=w-1)vis.add(atom[countr_zero(w)]);
    F m=tr(vis,tau);for(int j=0;j<4;j++)m.b[j]=~(m.b[j]|vis.b[j]);
    auto [it,fresh]=M.emplace(m,false);
    if(fresh){
     it->second=T.hit(m);
     if(M.size()<8192||M.size()%8191==0){if(it->second!=T.literal(m))return 8;++checks;}
    }
    if(!it->second)continue;++tri;
    End R;int H=63^(1<<om);
    for(int j=1;j<32;j++)R.c[j]=product[cap5(g.c,insert(H,j))][b.c[insert(s,j)]];
    auto d=fast_demand(R,mono,1);
    if(any_of(d.a.begin(),d.a.end(),[](int q){return !q;})||!enoughGB(d,m))continue;++gate;
    out<<dec<<s+64*om<<" "<<hex<<b.f<<" "<<i<<" 0 ";
    for(U x:m.b)out<<x<<" ";for(auto q:d.a)out<<unsigned(q)<<" ";out<<"\n";
   }
  }
  cout<<"H/E shape "<<s+64*om<<" coarse "<<total<<" trie necessary "<<tri<<" after cap and scalar "<<gate<<" distinct cumulative "<<M.size()<<" direct trie controls "<<checks<<endl;
 }
}
#endif
#endif
