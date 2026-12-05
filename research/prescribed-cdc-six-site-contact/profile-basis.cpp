#define main prior
#include "base.cpp"
#undef main
struct Row{U f;int s;bool live;vector<pair<U,int>> orbital;};
vector<Row> A;
array<vector<tuple<U,int>>,64>B;
unordered_set<U> considered;
bool sub(U a,U b){return (a&~b)==0;}
uint64_t cap=100000000,attempts=0;
int widthCap=32;
void push(U z,int s){
 if(!considered.insert(z).second)return;
 for(auto [v,i]:B[s])if(A[i].live&&sub(v,z))return;
 set<U> var;
 for(int i=0;i<720;i++){
  H h=0,l=0;
  for(H q=high(z);q;q&=q-1)h|=tab[i][0][__builtin_ctz(q)];
  for(H q=low(z);q;q&=q-1)l|=tab[i][1][__builtin_ctz(q)];
  var.insert(mk(h,l));
 }
 for(auto [v,i]:B[s])if(A[i].live&&sub(z,v))A[i].live=false;
 int i=A.size();vector<pair<U,int>> Q;
 for(auto v:var){
  considered.insert(v);int k=support(v);
  B[k].push_back({v,i});Q.push_back({v,k});
 }
 A.push_back({*var.begin(),support(*var.begin()),true,move(Q)});
}
int main(int argc,char**argv){
 assert(argc==3);widthCap=stoi(argv[1]);cap=stoull(argv[2]);
 array<int,6>p{0,1,2,3,4,5};do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<720;i++)for(int t=0;t<2;t++)for(int j=0;j<32;j++)tab[i][t][j]=H(1)<<apply(j,t,perms[i]);
 push(mk(1,2),1);
 for(int i=0;i<A.size();i++){
  if(i%50==0)cout<<"index "<<i<<" history "<<A.size()<<" considered "<<considered.size()<<" orbit joins "<<attempts<<endl;
  if(!A[i].live)continue;
  U a=A[i].f;int s=A[i].s;
  for(int j=0;j<=i&&A[i].live;j++)if(A[j].live){
   auto Q=A[j].orbital;
   for(auto [b,t]:Q){
    if(!A[j].live||!A[i].live)break;
    if(attempts++>=cap||A.size()>20000){cout<<"UNKNOWN "<<attempts<<" history "<<A.size()<<endl;return 3;}
    H h=sum(low(a),low(b)),v=sum(high(a),low(b))|sum(low(a),high(b));
    if(__builtin_popcount(h)<=widthCap&&__builtin_popcount(v)<=widthCap)push(mk(h,v),s|t);
   }
  }
 }
 array<int,7> counts{},labs{};int minP=32,minV=32;
 int mP=32,mV=32;uint64_t terminal=0;int nfull=0;
 ofstream o("MARGINAL.out");
 for(auto &a:A)if(a.live){
  int s=__builtin_popcount(a.s);counts[s]++;labs[s]+=a.orbital.size();
  o<<hex<<a.f<<dec<<" "<<a.s<<" "<<a.orbital.size()<<"\n";
  if(s==6){minP=min(minP,__builtin_popcount(high(a.f)));minV=min(minV,__builtin_popcount(low(a.f)));++nfull;}
 }
 for(auto&a:A)if(a.live&&a.s==63)for(auto&b:A)if(b.live&&b.s==63)for(auto [v,_]:b.orbital){
  mP=min(mP,__builtin_popcount(sum(low(a.f),low(v))));
  mV=min(mV,__builtin_popcount(sum(high(a.f),low(v))|sum(low(a.f),high(v))));terminal++;
 }
 cout<<"COMPLETE "<<attempts<<" joins "<<A.size()<<" historical, counts";for(int s=1;s<=6;s++)cout<<" "<<counts[s]<<"/"<<labs[s];
 cout<<"; full marginals min "<<minP<<"/"<<minV<<" over "<<nfull<<"; full/full minima "<<mP<<"/"<<mV<<" via "<<terminal<<" probes"<<endl;
}
