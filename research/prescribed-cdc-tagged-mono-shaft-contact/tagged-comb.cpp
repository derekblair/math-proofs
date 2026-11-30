#define main saved_main
#include "ordinary.cpp"
#undef main
using S=Search<5>;using V=S::P;
struct Tag{
 V a,b;
 bool operator==(Tag const&)const=default;
 auto operator<=>(Tag const&)const=default;
};
struct H{size_t operator()(Tag const&t)const{
 uint64_t a=7417;
 for(auto z:t.a)a=(a^z)*0x9e3779b97f4a7c15ULL;
 for(auto z:t.b)a=(a^z)*0x9e3779b97f4a7c15ULL;
 return a^(a>>34);
}};
struct URow{V f,l,r;int s,n;string w;};
struct State{Tag p;int sup;bool live;string w;vector<Tag> o;};
S sr;
vector<int> perms;
vector<URow> all,small;
vector<State> st;
array<vector<pair<int,int>>,32> ix;
array<unordered_set<Tag,H>,32> seen;
uint64_t ntry=0,tt=0;
int best=256;
V OR(V a,V const&b){for(int i=0;i<4;i++)a[i]|=b[i];return a;}
V sum(V const&a,V const&b){return S::count(a)>S::count(b)?S::xorSum(b,a):S::xorSum(a,b);}
Tag join(Tag const&a,URow const&b){
 V p=sum(S::image(a.b,sr.L),b.r);
 V q=OR(sum(S::image(a.a,sr.L),b.r),sum(S::image(S::image(a.b,sr.T),sr.C),b.l));
 return Tag{OR(p,S::image(p,sr.T)),q};
}
bool le(Tag const&q,Tag const&p){return S::sub(q.a,p.a)&&S::sub(q.b,p.b);}
int num(Tag const&a){return S::count(a.a)+S::count(a.b);}
bool terminal(Tag const&p,string const&w){
 for(auto& t:small){
  ++tt;
  int n=S::count(join(p,t).b);
  if(n<best){
   best=n;
   cout<<"new terminal min "<<n<<" tagged "<<w<<" ordinary "<<t.w<<" after "<<tt<<endl;
  }
  if(n<=128)return false;
 }
 return true;
}
int keep(Tag const&t,int s,string const&w){
 int a=S::count(t.a),b=S::count(t.b);
 if(a>=99&&b>=99)return 0;
 if(!seen[s].insert(t).second)return 0;
 for(auto[i,j]:ix[s])if(st[i].live&&le(st[i].o[j],t))return 0;
 map<Tag,pair<string,int>> orb;
 for(int k:perms){
  Tag z{S::image(t.a,sr.perm[k]),S::image(t.b,sr.perm[k])};
  int sy=0;for(int i=0;i<5;i++)if(s>>i&1)sy|=1<<sr.lab[k][i];
  string u=w;for(char&c:u)if(c>='0'&&c<='4')c='0'+sr.lab[k][c-'0'];
  orb.try_emplace(z,u,sy);
 }
 for(auto[i,j]:ix[s])if(st[i].live&&le(t,st[i].o[j]))st[i].live=false;
 auto at=orb.begin();
 State r{at->first,at->second.second,true,at->second.first,{}};
 for(auto&[x,t]:orb){
  seen[t.second].insert(x);ix[t.second].push_back({int(st.size()),int(r.o.size())});
  r.o.push_back(x);
 }

 st.push_back(move(r));
 return 1;
}
int main(int argc,char**argv){
 assert(argc==4);uint64_t budget=stoull(argv[3]);sr.init();
 for(int j=0;j<sr.lab.size();j++)if(!sr.lab[j][0])perms.push_back(j);
 ifstream src(argv[1]),wt(argv[2]);int s,n,o;string w;
 map<V,string> allf;
 while(src>>dec>>s>>n>>o){
  V f;for(auto&v:f)src>>hex>>v;assert(wt>>w);
  for(int j=0;j<sr.lab.size();j++){
   V q=S::image(f,sr.perm[j]);string p=w;
   for(char&c:p)if(c>='0'&&c<='4')c='0'+sr.lab[j][c-'0'];
   allf.try_emplace(q,p);
  }
 }
 for(auto&[f,txt]:allf){
  URow u{f,S::image(f,sr.L),S::image(f,sr.C),sr.support(f),S::count(f),txt};
  all.push_back(u);
  if(u.s==31&&u.n<=24)small.push_back(u);
 }
 sort(all.begin(),all.end(),[](auto&a,auto&b){return a.n<b.n;});
 cout<<"untagged rows "<<all.size()<<" physical small terminal partners "<<small.size()<<endl;
 Tag leaf{};S::add(leaf.b,1);keep(leaf,1,"t");
 map<int,uint64_t> reached;
 for(int i=0;i<st.size();i++){
  if(!st[i].live)continue;
  Tag p=st[i].p;int sup=st[i].sup;string w=st[i].w;
  if(i%10==0)cout<<"index "<<i<<" total "<<st.size()<<" tried "<<ntry<<" terminal "<<tt<<endl;
  for(auto&u:all){
   if(u.n!=1)continue;
   if(++ntry>budget){cout<<"UNKNOWN "<<i<<" "<<st.size()<<" initial "<<ntry<<" min "<<best<<endl;return 3;}
   if(keep(join(p,u),sup|u.s,"("+w+","+u.w+")")<0){
    cout<<"PHYSICAL MAJORITY FAILURE"<<endl;return 4;
   }
  }
 }
 cout<<"mono-shaft closure COMPLETE historical "<<st.size()<<" joins "<<ntry<<endl;
 ofstream out("COMB.out");
 int A=0,total=0,fast=0;
 for(auto const&s:st)if(s.live){
  for(auto x:s.p.a)out<<hex<<x<<" ";for(auto x:s.p.b)out<<hex<<x<<" ";
  out<<dec<<s.sup<<" "<<s.o.size()<<" "<<s.w<<"\n";
  if(s.sup!=31)continue;
  ++A;total+=s.o.size();
  if(S::count(s.p.a)>=99||S::count(s.p.b)>=99){++fast;continue;}
  for(auto&u:all)if(u.s==31){
   ++tt;int n=S::count(join(s.p,u).b);
   if(n<best){best=n;cout<<"min "<<n<<" tagged "<<s.w<<" ordinary "<<u.w<<" after "<<tt<<endl;}
   if(n<99){cout<<"LITERAL CONDITIONED NEGATIVE"<<endl;return 4;}
  }
 }
 cout<<"full retained "<<A<<" literal "<<total<<" fast passed "<<fast<<" exact terminal joins "<<tt<<" min "<<best<<endl;
}
