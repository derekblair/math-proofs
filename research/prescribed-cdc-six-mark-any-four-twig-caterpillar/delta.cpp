#include "cuts.hpp"
int main(int argc,char**argv){
 assert(argc==5);c_init();unordered_set<RootState,RH> have;
 ifstream f(argv[1],ios::binary);RootState z;
 while(f.read((char*)&z,sizeof z))have.insert(z);
 ifstream rows(argv[2]); uint64_t b;string C;
 set<RootState> known[5],miss[5];
 vector<RootState> cur; unordered_set<RootState,RH> delta;
 while(rows>>hex>>b>>C){
  RootState s{};
  for(int v=0;v<64;v++)if(b>>v&1){
   int h=0,l=0;int x[4]{v&3,v>>2&3,v>>4&3,1^(v&3)^(v>>2&3)^(v>>4&3)};
   for(int j=0;j<4;j++){h|=(x[j]>>1)<<j;l|=(x[j]&1)<<j;}
   on(s.f,32*h+l);
  }
  if(pure(s.f,size(s.f)))continue;
  for(int m=0;m<64;m++)s.c[m]=keep(m)?C[15&m]-'0':0;
  int support=0;for(int j=0;j<4;j++)support+=s.c[1<<j]>0;
  s=norm(s);
  (have.contains(s)?known[support]:miss[support]).insert(s);
 }
 for(int s=1;s<=4;s++){for(auto const& z:miss[s])if(delta.insert(z).second)cur.push_back(z);}
 for(int s=1;s<=4;s++)cout<<s<<" rows found "<<known[s].size()<<" absent "<<miss[s].size()<<endl;
for(int depth=0;!cur.empty();depth++){
 vector<RootState> next;
 for(auto const&a:cur)for(int m=0;m<6;m++){
  auto f=mono(a.f,m);int n=size(f);
  if(n>512||pure(f,n))continue;
  auto v=norm({f,cap(a.c,m)});
  if(!have.contains(v)&&delta.insert(v).second)next.push_back(v);
  if(delta.size()>=stoull(argv[4])){cout<<"UNKNOWN cap "<<delta.size()<<endl;return 3;}
 }
 cout<<"depth "<<depth<<" layer "<<cur.size()<<" total "<<delta.size()<<endl;
 cur.swap(next);
}
vector<RootState> out(delta.begin(),delta.end());sort(out.begin(),out.end());
ofstream g(argv[3],ios::binary);for(auto const& r:out)g.write((char*)&r,sizeof r);
}
