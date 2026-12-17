#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using F=array<U,16>;
using P=array<int,6>;using Map=array<uint16_t,1024>;
struct H{size_t operator()(F const&f)const{U x=13;for(U a:f)x=(x^a)*0x9e3779b97f4a7c15ULL;return x^(x>>41);}};
void on(F&f,int x){f[x>>6]|=U(1)<<(x&63);}
template<class G>void each(F const&f,G g){for(int a=0;a<16;a++)for(U c=f[a];c;c&=c-1)g(64*a+__builtin_ctzll(c));}
int size(F const&f){int n=0;for(U a:f)n+=__builtin_popcountll(a);return n;}
int parity(int n){return __builtin_popcount(n)&1;}
int hi(int a){return (a>>5)|(parity(a>>5)<<5);}
int lo(int a){return (a&31)|((1^parity(a&31))<<5);}
F img(F const&f,Map const& m){F t{};each(f,[&](int x){on(t,m[x]);});return t;}
U off(U f,int j){
 if(j&1)f=((f&0x5555555555555555ull)<<1)|((f>>1)&0x5555555555555555ull);
 if(j&2)f=((f&0x3333333333333333ull)<<2)|((f>>2)&0x3333333333333333ull);
 if(j&4)f=((f&0x0f0f0f0f0f0f0f0full)<<4)|((f>>4)&0x0f0f0f0f0f0f0f0full);
 if(j&8)f=((f&0x00ff00ff00ff00ffull)<<8)|((f>>8)&0x00ff00ff00ff00ffull);
 if(j&16)f=((f&0x0000ffff0000ffffull)<<16)|((f>>16)&0x0000ffff0000ffffull);
 if(j&32)f=(f<<32)|(f>>32);return f;
}
bool stable(F const&f,int d){
 for(int i=0;i<16;i++)if(f[i^(d>>6)]!=off(f[i],d&63))return false;
 return true;
}
bool pure(F const&f,int n){
 if(n%4)return false;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){int d=((1<<i)^(1<<j))&31;if(stable(f,d)&&stable(f,d<<5))return true;}
 return false;
}
uint64_t trials=0; Map L,R,T; vector<P> perms; vector<Map> actions;
vector<vector<int>> allPerms[7]; map<P,int> pidx;
void init(){
 P p{0,1,2,3,4,5};do{
  Map M{};for(int a=0;a<1024;a++){
   int h=hi(a),l=lo(a),u=0,v=0;
   for(int i=0;i<6;i++){u|=(h>>i&1)<<p[i];v|=(l>>i&1)<<p[i];}
   M[a]=32*(u&31)+(v&31);
   L[a]=32*(a&31)+(a>>5); R[a]=32*(a&31)+((a>>5)^(a&31)); T[a]=32*(a>>5)+((a>>5)^(a&31));
  } pidx[p]=perms.size();perms.push_back(p);actions.push_back(M);
 }while(next_permutation(p.begin(),p.end()));
}
F normalize(F const&f){
 array<pair<int,int>,6> q{};
 array<int,6> zeros{},as{},bs{};
 each(f,[&](int x){int p=hi(x),v=lo(x);for(int i=0;i<6;i++){
   int a=2*(p>>i&1)+(v>>i&1);
   zeros[i]+=a==0;as[i]+=a==1;bs[i]+=a==2;
 }});
 for(int i=0;i<6;i++)q[i]={zeros[i]*66049+as[i]*257+bs[i],i};
 sort(q.begin(),q.end());
 P p;F best;bool first=true;
 auto emit=[&](){F y=img(f,actions[pidx.at(p)]);if(first||y<best){first=false;best=y;}};
 auto go=[&](auto const&self,int l)->void {
  if(l==6){emit();return;}
  int r=l+1;while(r<6&&q[r].first==q[l].first)++r;
  array<int,6> t{};for(int i=l;i<r;i++)t[i]=q[i].second;
  do{for(int i=l;i<r;i++)p[t[i]]=i;self(self,r);}while(next_permutation(t.begin()+l,t.begin()+r));
 };go(go,0);
 return best;
}
int dirty(F const&f){
 int z=0;each(f,[&](int x){z|=63^(hi(x)|lo(x));});return z;
}
struct Input{F f,l,r,t;int s,n,di,src,p;};
struct State{F f,l,r,t;int n,di;};
vector<Input> ori[6],lab[6]; vector<State>S;
unordered_set<F,H> have;
F merge(F const&A,F const&T_A,F const&B,F const&T_B){
 F c{};int nu=0;
 for(int a=0;a<16;a++)for(U m=A[a];m;m&=m-1){
  int b=__builtin_ctzll(m),u=64*a+b,tu=T[u];
  for(int j=0;j<16;j++)c[j^a]|=off(B[j],b)|off(T_B[j^(tu>>6)^a],tu&63);
  if(++nu%4==0&&size(c)>256)return c;
 }
 return c;
}
F fork(Input const&a,Input const&b){
 if(a.n<=b.n)return merge(a.l,a.l,b.r,b.t);
 F t=img(a.l,T);
 return merge(b.r,b.t,a.l,t);
}
F fork(State const&a,Input const&b){
 if(a.n<=b.n)return merge(a.l,a.t,b.r,b.t);
 return merge(b.r,b.t,a.l,a.t);
}
bool add(F const&x,int mustDirty=0){
 int n=size(x);
 if(n>256)return false;
 int d=dirty(x);
 if(mustDirty&~d)abort();
 if(n==256&&d!=63)return false;
 if(n==255&&__builtin_popcount(d)<5)return false;
 if(pure(x,n))return false;
 if(d==63){
  cout<<"FOUND fully dirty exact width "<<n<<" profile ";
  for(U a:x)cout<<hex<<a<<" "; cout<<dec<<endl;
  exit(42);
 }
 F f=normalize(x);
 if(!have.insert(f).second)return false;
 auto l=img(f,L),r=img(f,R);
 S.push_back({f,l,r,img(l,T),n,dirty(f)});return true;
}
int main(int argc,char**argv){
 assert(argc==4);init();
 uint64_t limit=stoull(argv[2]);int maxS=stoi(argv[3]);
 ifstream in(argv[1]);int k,n,j=0;
 while(in>>k>>n){
  F f{};for(int i=0;i<n;i++){int a;in>>a;on(f,a);}
  int s=(1<<k)-1;
  auto make=[&](F const&v,int m,int p){F a=img(v,L),b=img(v,R);return Input{v,a,b,img(b,T),m,n,dirty(v)&m,j,p};};
  ori[k].push_back(make(f,s,0));unordered_set<F,H> seen;
  for(int p=0;p<perms.size();p++){
   F v=img(f,actions[p]);if(!seen.insert(v).second)continue;
   int m=0; for(int i=0;i<k;i++)m|=1<<perms[p][i];
   lab[k].push_back(make(v,m,p));
  }
  j++;
 }
 for(int k=1;k<6;k++)cout<<"k "<<k<<" input "<<ori[k].size()<<" expanded "<<lab[k].size()<<endl;
 auto prog=[&](string tag){cout<<tag<<" joins "<<trials<<" states "<<S.size()<<endl;};
 auto stop=[&](){if(trials>=limit||S.size()>=maxS){prog("UNKNOWN resource bound");exit(3);}};
 for(int k=1;k<6;k++)for(int h=k;h<6;h++){
  if(k+h<6)continue;
  prog("basal "+to_string(k)+"/"+to_string(h)+" start");
  for(auto&a:ori[k])for(auto& b:lab[h]){
   if((a.s|b.s)!=63|| (k==h&&a.src>b.src))continue;
   stop();trials++;F z=fork(a,b);
   if(size(z)<=256&&dirty(z)==63){
    cout<<"terminal basal recipe "<<a.src<<" "<<b.src<<" perm "<<b.p<<endl;
   }
   add(z);
  }
  prog("basal "+to_string(k)+"/"+to_string(h)+" exact");
 }
 prog("All basal cases pass");
 {ofstream out("BASAL.out");array<int,257> hist{};for(auto&s:S){hist[s.n]++; for(U w:s.f)out<<hex<<w<<" ";out<<dec<<s.n<<" "<<s.di<<"\n";}
  for(int n=0;n<=256;n++)if(hist[n])cout<<"width "<<n<<" basal "<<hist[n]<<endl;
 }
 for(int i=0;i<S.size();i++){
  State a=S[i];
  if(i%100==0)prog("rooted comb unary "+to_string(i));
  for(int k=1;k<6;k++)for(auto& b:lab[k]){
   if(a.n>=255&&k>1)continue;
   stop();trials++;F z=fork(a,b);
   if(size(z)<=256&&dirty(z)==63){
    cout<<"terminal comb recipe "<<i<<" "<<b.src<<" perm "<<b.p<<endl;
    for(U x:a.f)cout<<hex<<x<<" ";cout<<dec<<endl;
   }
   add(z,a.di);
  }
 }
 prog("COMPLETE NO K-FREE FULLY DIRTY COMB");
 return 0;
}
