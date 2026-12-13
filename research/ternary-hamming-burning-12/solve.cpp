#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <functional>
const int N=12;
using Id=uint32_t;
int dist(Id a,Id b){Id d=a^b;return __builtin_popcount((d|d>>1)&0x55555555);}
int p[5][3]={{0,0,0},{0,0,1},{0,1,0},{0,1,1},{0,1,2}};
int cut[]={322545,195825,94449,35313,9969,2049,289,25,1,0};
int tails[10];
std::array<int,5> cnt;size_t triples=0, survive=0, fours=0, fouryes=0;
int mark[12];
void include_word(std::vector<Id>&v,Id const *Cs,int j,Id x=0,int i=0){
 if(i==N){for(int h=0;h<j;++h)if(dist(x,Cs[h])<=8-h)return;v.push_back(x);return;}
 for(int a=0;a<3;++a)include_word(v,Cs,j,x|(a<<(2*i)),i+1);
}
int outside3(){
 constexpr int Z=10*9*8;
 int a[Z]={1},b[Z]={};int id=0;
 for(int k=0;k<N;++k){const int *c=p[mark[k]];
   std::fill(b,b+Z,0);
   for(int i=0;i<10;++i)for(int j=0;j<9;++j)for(int z=0;z<8;++z){
     int f=a[(i*9+j)*8+z];if(!f)continue;
     for(int r=0;r<3;++r)b[(std::min(9,i+(r!=c[0]))*9+std::min(8,j+(r!=c[1])))*8+ std::min(7,z+(r!=c[2]))]+=f;
   }
   std::copy(b,b+Z,a);
 }
 return a[Z-1];
}
void scan4(const std::vector<Id>& v){
 int best=v.size();int exact=0,pos=0;
 std::function<void(int,int,Id)>go=[&](int k,int d,Id z){
  if(k==5){
   ++fours;++exact;int remain=0;
   for(Id w:v)remain+=dist(w,z)>5;
   best=std::min(best,remain);
   if(remain<=tails[4]){++fouryes;++pos;std::cout<<"FOUR SURVIVOR "<<z<<" remain "<<remain<<'\n';}
   return;
  }
  for(int a=0;a<=cnt[k];++a)for(int b=0;b<=cnt[k]-a;++b){
   int c=cnt[k]-a-b;if(k==0&&c)continue;
   Id y=z;for(int j=0;j<b;++j)y|=1u<<(2*(d+a+j));for(int j=0;j<c;++j)y|=2u<<(2*(d+a+b+j));
   go(k+1,d+cnt[k],y);
  }
 };
 go(0,0,0);std::cout<<"FOUR reps "<<exact<<" min "<<best<<" survivors "<<pos<<" tail "<<tails[4]<<'\n';
}
void scenario(){
 ++triples;Id C[3]={};int j=0;
 for(int a=0;a<5;++a)for(int k=0;k<cnt[a];++k){for(int i=0;i<3;++i)C[i]|=p[a][i]<<(2*j);mark[j++]=a;}
 int no=outside3();
 if(no<=tails[3]){++survive;std::cout<<"TRIPLE "<<no<<": ";for(int a:cnt)std::cout<<a<<" ";std::cout<<"\n";
  std::vector<Id> v;include_word(v,C,3);if((int)v.size()!=no)std::abort();
  scan4(v);
 }
}
void go(int k,int r){if(k==4){cnt[4]=r;scenario();return;}for(int a=0;a<=r;++a){cnt[k]=a;go(k+1,r-a);}}
int main(){for(int i=8;i>=0;--i)tails[i]=tails[i+1]+cut[i];go(0,N);std::cout<<"totals "<<triples<<' '<<survive<<' '<<fours<<' '<<fouryes<<'\n';}
