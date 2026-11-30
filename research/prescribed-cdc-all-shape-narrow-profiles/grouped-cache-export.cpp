#define main oldmain
#include "search.cpp"
#undef main
struct Group{array<int,6> mask;int support;vector<Input> rows;};
static const int l[4]={0,2,1,3},r[4]={0,3,1,2};
static const int thin[6]={1,2,12,13,14,15};
struct Memo {
 array<F,1024> affine;
 explicit Memo(State const&a){
  for(int y=0;y<1024;y++){
   int t=T[y];
   for(int j=0;j<16;j++)affine[y][j]=off(a.l[j^(y>>6)],y&63)|off(a.t[j^(t>>6)],t&63);
  }
 }
 F join(F const&Y) const {
  F C{};int n=0;
  for(int k=0;k<16;k++)for(U z=Y[k];z;z&=z-1){
   auto const&V=affine[64*k+__builtin_ctzll(z)];
   for(int j=0;j<16;j++)C[j]|=V[j];
   if(++n%4==0&&size(C)>256)return C;
  }
  return C;
 }
};

int main(int argc,char**argv){
 assert(argc==6||argc==7);init();U exactBound=stoull(argv[3]),groupsBound=stoull(argv[4]);int statesBound=stoi(argv[5]);
 map<int,Group> groups;
 ifstream in(argv[1]);int k,n,j=0;
 while(in>>k>>n){
  F f{};array<int,6>M{};
  for(int i=0;i<n;i++){
   int a;in>>a;on(f,a);
   for(int m=0;m<6;m++)M[m]|=1<<(2*(hi(a)>>m&1)+(lo(a)>>m&1));
  }
  unordered_set<F,H> seen;
  for(int p=0;p<perms.size();p++){
   F v=img(f,actions[p]);if(!seen.insert(v).second)continue;
   int s=0,g=0;array<int,6> N{};
   for(int i=0;i<6;i++){
    if(i<k)s|=1<<perms[p][i];
    g|=M[i]<<(4*perms[p][i]);
    N[perms[p][i]]=M[i];
   }
   auto a=img(v,L),b=img(v,R);
   auto [it,_]=groups.try_emplace(g,Group{N,s,{}});
   it->second.rows.push_back(Input{v,a,b,img(b,T),s,n,dirty(v)&s,j,p});
  }
  j++;
 }
 ifstream q(argv[2]);vector<State> bs;F f{};int d;
 while(q>>hex>>f[0]){
  for(int i=1;i<16;i++)q>>hex>>f[i];
  q>>dec>>n>>d;assert(d==dirty(f)&&n==size(f));
  auto a=img(f,L),b=img(f,R);
  assert(have.insert(f).second);
  bs.push_back({f,a,b,img(a,T),n,d});
 }
 sort(bs.begin(),bs.end(),[](auto const&x,auto const&y){
  return pair{-__builtin_popcount(x.di),x.n}<pair{-__builtin_popcount(y.di),y.n};
 });
 S=move(bs);
 U probes=0,buckets=0,skipped=0;
 cout<<"input seeds "<<S.size()<<" grouped signatures "<<groups.size()<<endl;
 int from=0;
 if(argc==7){
   ifstream p(argv[6]);assert(p>>from);
   S.clear();have.clear();
   while(p>>hex>>f[0]){
     for(int j=1;j<16;j++)p>>f[j];int a,b;p>>dec>>a>>b;
     auto l=img(f,L),r=img(f,R);
     assert(have.insert(f).second);S.push_back({f,l,r,img(l,T),a,b});
   }
   assert(from>=0&&from<S.size());
 }
 auto snap=[&](int start){
   ofstream o("CACHED.checkpoint");o<<start<<endl;
   for(auto const&s:S){for(U x:s.f)o<<hex<<x<<" ";o<<dec<<s.n<<" "<<s.di<<"\n";}
 };
 for(int i=from;i<S.size();i++){
  State a=S[i];array<array<int,16>,6> bound{};
  int A[6][4]{};each(a.f,[&](int x){for(int k=0;k<6;k++)A[k][2*(hi(x)>>k&1)+(lo(x)>>k&1)]++;});
  for(int k=0;k<6;k++)for(int m:thin){
   int f[4]{};for(int u=0;u<4;u++)if(A[k][u])for(int v=0;v<4;v++)if(m>>v&1){
    f[l[u]^r[v]]=max(f[l[u]^r[v]],A[k][u]);f[r[u]^l[v]]=max(f[r[u]^l[v]],A[k][u]);
   }
   bound[k][m]=f[0]+f[1]+f[2]+f[3];
  }
  if(i%100==0)cout<<"parent "<<i<<" reached "<<S.size()<<" exact "<<probes<<" groups "<<buckets<<" scalar avoided "<<skipped<<endl;
  unique_ptr<Memo> memo;
  for(auto const&[tag,g]:groups){
   if(a.n>=255&&__builtin_popcount(g.support)>1)continue;
   if(buckets==groupsBound){
    cout<<"UNKNOWN at parent "<<i<<" states "<<S.size()<<" exact "<<probes<<" groups "<<buckets<<" scalar avoided "<<skipped<<endl;snap(i);return 3;
   } ++buckets;
   bool ok=true;for(int k=0;k<6;k++)if(bound[k][g.mask[k]]>256){ok=false;break;}
   if(!ok){skipped+=g.rows.size();continue;}
   for(auto const&b:g.rows){
    if(probes==exactBound||S.size()>=statesBound){
     cout<<"UNKNOWN at parent "<<i<<" states "<<S.size()<<" exact "<<probes<<" groups "<<buckets<<" scalar avoided "<<skipped<<endl;snap(i);return 3;
    } ++probes;
    if(!memo)memo=make_unique<Memo>(a);
    F z=memo->join(b.r);
    if(probes<40000 && probes%13==0){
      F old=fork(a,b);
      assert((size(z)>256&&size(old)>256)||z==old);
    }
    if(size(z)<=256&&dirty(z)==63&&!pure(z,size(z))){
     cout<<"TERMINAL from parent "<<i<<" offarm source "<<b.src<<" relabel "<<b.p<<endl;
     for(U x:a.f)cout<<hex<<x<<" ";cout<<dec<<endl;
     for(U x:b.f)cout<<hex<<x<<" ";cout<<dec<<endl;
    }
    add(z,a.di);
   }
  }
 }
 {
 ofstream out("COMB.out");
 vector<F> Fs;for(auto const&s:S)Fs.push_back(s.f);
 sort(Fs.begin(),Fs.end());
 for(auto const&f:Fs){for(U x:f)out<<hex<<x<<" ";out<<dec<<size(f)<<" "<<dirty(f)<<"\n";}
 }
 cout<<"COMPLETE at "<<S.size()<<" states exact "<<probes<<" groups "<<buckets<<" scalar avoided "<<skipped<<endl;
}
