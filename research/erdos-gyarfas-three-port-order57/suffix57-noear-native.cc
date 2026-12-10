#define main ear55_original_main
#include "suffix57-native.cc"
#undef main
static string serialize(const vector<int>&x){
 string s;for(int a:x){if(!s.empty())s+=',';s+=to_string(a);}return s;
}
static string unroll(const array<int,6>&a){
 string s;for(int x:a)s+=char('0'+x);return s;
}
static string minMode(const array<int,6>&a){
 string s="222222";
 for(int add:{0,2,4})for(bool rev:{false,true}){
  string y;for(int i=0;i<6;i++)y+=char('0'+a[(rev?add-i+11:i+add)%6]);
  s=min(s,y);
 }
 return s;
}
static bool canonical(const vector<int>& a,const vector<int>& b){
 const string z=serialize(a)+"/"+serialize(b);
 for(int k=0;k<3;k++)for(int mask=0;mask<8;mask++){
  vector<int> A,B;int ext=0;
  for(int i:a)A.push_back(2*((i/2+k)%3)+((i%2)^((mask>>(i/2))&1)));
  for(int i:b)if(i<6)B.push_back(2*((i/2+k)%3)+((i%2)^((mask>>((i/2+1)%3))&1)));else ++ext;
  sort(A.begin(),A.end());sort(B.begin(),B.end());
  for(int j=0;j<ext;++j)B.push_back(6+j);
  if(serialize(A)+"/"+serialize(B)<z)return false;
 }
 return true;
}
static bool run(Solver& s,const array<int,6>&m,const vector<int>& a,const vector<int>& b,bool&rejected){
 rejected=false;
 const int e=accumulate(m.begin(),m.end(),0),t=int(a.size());
 auto add=[&](int u,int v){if(!s.append(u,v)){rejected=true;return false;}return true;};
 for(int i=0;i<6;++i)if(!add(i,(i+1)%6)||!add(i,6+i))return false;
 int k=12;vector<int> B[6],bp,bm;
 for(int i=0;i<6;++i)for(int j=0;j<2;++j){B[i].push_back(k);(i%2?bm:bp).push_back(k);++k;}
 for(int i=0;i<6;++i)for(int x:B[i])if(!add(6+i,x))return false;
 for(int i=0;i<6;++i)for(int j=0;j<m[i];++j)
  if(!add(B[i][m[(i+5)%6]+j],B[(i+1)%6][j]))return false;
 for(int j:a)s.marked[bp[j]]=true;
 for(int x:bm)while(s.d[x]<3){s.P.push_back(k);if(!add(x,k++))throw runtime_error("bad tree");}
 for(int x:bp)while(s.d[x]<(s.marked[x]?2:3)){s.L.push_back(k);if(!add(x,k++))throw runtime_error("bad tree");}
 if(int(s.P.size())!=12-e||int(s.L.size())!=12-e-t)throw runtime_error("geometry");
 for(int j=0;j<e+4+t;++j)s.Y.push_back(k++);
 for(int j=0;j<e+5;++j)s.X.push_back(k++);
 if(k!=N)throw runtime_error("order");
 s.dst=s.P;s.dst.insert(s.dst.end(),s.X.begin(),s.X.end());
 s.src=s.L;s.src.insert(s.src.end(),s.Y.begin(),s.Y.end());
 for(int j:b)s.marked[s.dst[j]]=true;
 for(int x:s.dst)s.rem.push_back((s.marked[x]?2:3)-s.d[x]);
 for(int x:s.src)s.need.push_back(3-s.d[x]);
 if(accumulate(s.rem.begin(),s.rem.end(),0)!=accumulate(s.need.begin(),s.need.end(),0))throw runtime_error("capacity");
 for(int u:s.src){
  uint32_t q=0;
  for(int j=0;j<int(s.dst.size());++j)
   if(s.rem[j]>0&&find(s.G[u].begin(),s.G[u].begin()+s.d[u],s.dst[j])==s.G[u].begin()+s.d[u]&&s.safe(u,s.dst[j]))q|=uint32_t(1)<<j;
  s.opt.push_back(q);
 }
 return s.dfs((uint32_t(1)<<s.src.size())-1);
}
int main(int argc,char**argv){
 if(argc<6)return 2;
 const int e=stoi(argv[1]),t=stoi(argv[2]),mi=stoi(argv[3]),lo=stoi(argv[4]),hi=stoi(argv[5]);
 if(e<0||e>6||t<0||t>3||lo<0||hi<lo)return 2;
 Stats st;if(argc>6)st.cap=stoll(argv[6]);
 vector<array<int,6>> modes;
 for(int i=0;i<729;i++){
  array<int,6> m;int z=i;
  for(auto& a:m){a=z%3;z/=3;}
  bool pass=true;for(int j=0;j<6;j++)if(m[j]+m[(j+1)%6]>2)pass=false;
  if(pass&&accumulate(m.begin(),m.end(),0)==e&&unroll(m)==minMode(m))modes.push_back(m);
 }
 if(mi>=int(modes.size()))return 2;
 vector<int> A;vector<vector<int>> aa,bb;choose_n(6,t,0,A,aa);choose_n(17,3-t,0,A,bb);
 long long rejects=0; bool stop=false;
 vector<pair<string,int>> counts;
 for(int k=0;k<int(modes.size());++k){
  if(mi!=-1&&k!=mi)continue;
  auto m=modes[k];const auto name=unroll(m);
  int ord=0;for(const auto&a:aa)for(const auto&b:bb){
   const int h=12-e;int j=0;bool yes=true;
   for(int x:b)if(x>=h&&x!=h+j++){yes=false;break;}
   if(!yes||(name=="020202"&&!canonical(a,b)))continue;
   const int id=ord++;if(stop||id<lo||id>=hi)continue;
   ++st.seeds;bool rej=false;
   Solver s(st);stop=run(s,m,a,b,rej);if(rej)++rejects;
  }
  counts.emplace_back(name,ord);
 }
 cout<<"{\"e\":"<<e<<",\"t\":"<<t<<",\"mode\":"<<mi<<",\"lo\":"<<lo<<",\"hi\":"<<hi
     <<",\"seeds\":"<<st.seeds<<",\"rejects\":"<<rejects<<",\"nodes\":"<<st.nodes<<",\"lookups\":"<<st.lookups<<",\"modeCounts\":[";
 for(size_t j=0;j<counts.size();++j)cout<<(j?",":"")<<"[\""<<counts[j].first<<"\","<<counts[j].second<<"]";
 cout<<"],\"witness\":";
 if(st.found){
  cout<<"{\"marks\":[";for(size_t i=0;i<st.marks.size();++i)cout<<(i?",":"")<<st.marks[i];
  cout<<"],\"E\":[";for(size_t i=0;i<st.hit.size();++i)cout<<(i?",":"")<<'['<<st.hit[i].first<<','<<st.hit[i].second<<']';cout<<"]}";
 } else cout<<"null";
 cout<<",\"capped\":"<<(st.capped?"true":"false")<<"}\n";
 return stop?1:0;
}
