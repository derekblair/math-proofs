#define main base_main
#include "profiles.cpp"
#undef main
struct Rec{F f;int n,d,idx;};
struct V{F f;int n,idx,p;array<uint16_t,3> anchors;};
array<vector<V>,1024> Pivots;
array<int,1024> freq{};
bool sub(F const&A,F const&B){
 for(int i=0;i<16;i++)if(A[i]&~B[i])return false;
 return true;
}
bool q(F const&f,int p){return f[p>>6]>>(p&63)&1;}
int main(int argc,char**argv){
 assert(argc==5);init();int bound=stoi(argv[2]),varBound=stoi(argv[3]),maxN=stoi(argv[4]);
 vector<Rec>S;ifstream in(argv[1]);F f{};int n,d,src=0;
 while(in>>hex>>f[0]){
  for(int i=1;i<16;i++)in>>f[i];in>>dec>>n>>d;assert(size(f)==n&&dirty(f)==d);
  if(n<=maxN){S.push_back({f,n,d,src});each(f,[&](int q){freq[q]++;});}
  src++;
 }
 stable_sort(S.begin(),S.end(),[](auto const&a,auto const&b){return tie(a.n,a.f)<tie(b.n,b.f);});
 U probes=0,actual=0;int kept=0,nv=0;
 ofstream out("MINIMUM.out"),w("MINIMUM-COVER.out");
 for(auto const& x:S){
  assert(x.n>=4);
  bool covered=false;vector<int> pivot;
  each(x.f,[&](int q){pivot.push_back(q);});
  sort(pivot.begin(),pivot.end(),[&](int r,int s){return Pivots[r].size()<Pivots[s].size();});
  for(int v:pivot){
   for(auto const&r:Pivots[v]){
    if(r.n>=x.n)break;
    if(!q(x.f,r.anchors[0])||!q(x.f,r.anchors[1])||!q(x.f,r.anchors[2]))continue;
    ++actual;
    if(sub(r.f,x.f)){
     w<<x.idx<<" "<<r.idx<<" "<<r.p<<endl;
     covered=true;break;
    }
   }
   probes+=Pivots[v].size();
   if(covered)break;
  }
  if(!covered){
   if(kept==bound||nv>=varBound){
    cout<<"UNKNOWN"<<endl;return 3;
   }
   unordered_set<F,H> have;
   for(int p=0;p<perms.size();p++){
    F f=img(x.f,actions[p]);if(!have.insert(f).second)continue;
    array<int,4> A{-1,-1,-1,-1};
    each(f,[&](int z){for(int i=0;i<4;i++)if(A[i]<0||pair{freq[z],z}<pair{freq[A[i]],A[i]}){for(int r=3;r>i;r--)A[r]=A[r-1];A[i]=z;break;}});
    assert(A[3]>=0);
    Pivots[A[0]].push_back({f,x.n,x.idx,p,{uint16_t(A[1]),uint16_t(A[2]),uint16_t(A[3])}});nv++;
   }
   for(U z:x.f)out<<hex<<z<<" ";out<<dec<<x.n<<" "<<x.d<<"\n";
   ++kept;w<<x.idx<<" "<<x.idx<<" "<<0<<endl;
  }
 }
 cout<<"COMPLETE "<<S.size()<<" exact orbit covers using "<<kept<<" minimum orbits "<<nv<<" distinct placements, probes "<<probes<<" bitmap checks "<<actual<<"\n";
}
