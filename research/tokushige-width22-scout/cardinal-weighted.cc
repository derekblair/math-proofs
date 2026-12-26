#include <bits/stdc++.h>
using namespace std;
using Key=array<int,9>;
uint64_t key(const Key& x){uint64_t k=0;for(int u:x)k=k*12+u;return k;}
vector<array<int,3>> cyc(array<int,3> x){
 vector<array<int,3>> a;
 for(int i=0;i<3;i++){a.push_back(x);rotate(x.begin(),x.begin()+1,x.end());}
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;
}
int main(int argc,char**argv){
 ifstream f(argv[1],ios::binary),g(argv[2],ios::binary);assert(f&&g);
 unsigned n1=stoul(argv[3]),n2=stoul(argv[4]);assert(8<=n1&&n1<=11&&6<=n2&&n2<=11);
 vector<unsigned char> buf((istreambuf_iterator<char>(f)),{});vector<unsigned char> left((istreambuf_iterator<char>(g)),{});assert(buf.size()%n2==0&&left.size()%n1==0);
 map<Key, unsigned> hs;unordered_map<uint64_t,unsigned> count;
 for(unsigned a=0;a<buf.size();a+=n2){
  Key x{};for(int k=0;k<n2;k++){int z=buf[a+k];assert(z<27);for(int r=0;r<3;r++){x[3*r+z%3]++;z/=3;}}

  for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){
   const int S[3]={b,c,d};Key y{};
   for(int r=0;r<3;r++)for(int v=0;v<3;v++)y[3*r+(v+S[r])%3]=x[3*r+v];
   count[key(y)]++;
  }
 }
 for(unsigned a=0;a<left.size();a+=n1){
  Key x{};for(unsigned k=0;k<n1;k++){int z=left[a+k];assert(z<27);for(int r=0;r<3;r++){x[3*r+z%3]++;z/=3;}}
  ++hs[x];
 }
 cerr<<"left records "<<left.size()/n1<<" distinct histograms "<<hs.size()<<" right orbit histograms "<<count.size()<<"\n";
 Key k{};int idx=0;
 while(cin>>k[0]){for(int j=1;j<9;j++)assert(cin>>k[j]);
  auto b=cyc({k[0],k[1],k[2]}),c=cyc({k[3],k[4],k[5]}),d=cyc({k[6],k[7],k[8]});
  uint64_t n=0;
  for(const auto& [x,multiplicity]:hs)for(const auto& v:b)for(const auto& w:c)for(const auto& z:d){
   Key y{};bool ok=true;
   for(int j=0;j<9;j++){y[j]=x[j]+(j<3?v[j]:j<6?w[j-3]:z[j-6]);if(y[j]<0||y[j]>int(n2)){ok=false;break;}}
   if(ok){auto it=count.find(key(y));if(it!=count.end())n+=uint64_t(multiplicity)*it->second;}
  }
  cout<<idx++<<" "<<n<<"\n";
 }
}
