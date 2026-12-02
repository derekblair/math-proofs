#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_map>
using namespace std;
struct M {int h; int A[6][6]={};};
using Row=bitset<256>;
using Table=array<array<Row,256>,8>;
using Dig=array<int,4>;
Dig dig(int z) {Dig S{};for(int i=0;i<4;i++){S[i]=z%4;z/=4;}return S;}
int support(Dig x){int z=0;for(int a=0;a<4;a++)if(x[a])z|=1<<a;return z;}
int need(Dig x,Dig c) {
 vector<pair<int,int>> A;
 int left=accumulate(x.begin(),x.end(),0),ans=-2*left;
 for(int i=0;i<4;i++)if(x[i])A.emplace_back(c[i],x[i]);
 sort(A.rbegin(),A.rend());
 for(auto [d,n]:A){left-=n;ans=max(ans,d-1-2*left);}
 return ans;
}
int main(int argc,char**argv) {
 ifstream input("WORDS456.txt");vector<M> models;int h,w;
 while(input>>h>>w){
   M m; m.h=h;int c=0;
   for(int i=0;i<h;i++)for(int j=i+1;j<h;j++){m.A[i][j]=w>>c++&1;m.A[j][i]=1-m.A[i][j];}
   models.push_back(m);
 }
 for(int which=1;which<2;which++){
   bool star=which;int required=star?14:9;
   int core[3][2]={{0,1},{star?0:1,2},{star?0:2,3}};
   Table total{};
   for(int k=4;k<=6;k++)for(int d=-1;d<=7-k;d++){
      Table common;for(auto &C:common)for(auto &r:C)r.set();
      for(auto &m:models)if(m.h==k){
       Dig a{},b{};int DL[6]={},DR[6]={};
       for(int i=0;i<k;i++){
        for(int j=0;j<i;j++)DL[i]+=2*m.A[j][i]-1;
        for(int j=i+1;j<k;j++)DR[i]+=2*m.A[i][j]-1;
       }
       Table local{};
       // cache each ordered credit tuple and side threshold.
       unordered_map<int,Row> ml,mr;
       auto opts=[&](Dig C,Dig P,int shift,unordered_map<int,Row>& cache)->const Row&{
        int z=0,t=0;for(int i=0;i<4;i++){if(C[i]<0||C[i]>=6||P[i]>2)abort();z=18*z+3*C[i]+P[i];t+=P[i];}
        if(auto k=cache.find(z);k!=cache.end())return k->second;
        Row result;
        for(int i=0;i<256;i++){
         auto X=dig(i);bool good=true;
         for(int q=0;q<4;q++){if(X[q]<P[q])good=false;X[q]-=P[q];}
         if(good&&need(X,C)-2*t<=shift)result.set(i);
        }
        return cache.emplace(z,result).first->second;
       };
       for(int p0=0;p0<k;p0++)for(int p1=0;p1<k;p1++)if(p1!=p0)
        for(int p2=0;p2<k;p2++)if(p2!=p0&&p2!=p1)
         for(int p3=0;p3<k;p3++)if(p3!=p0&&p3!=p1&&p3!=p2){
           Dig P={p0,p1,p2,p3};int f=0;
           for(int i=0;i<3;i++)f|=m.A[P[core[i][0]]][P[core[i][1]]]<<i;
           for(int t=0;t<4;t++){a[t]=DL[P[t]];b[t]=DR[P[t]];}
           vector<int> extra;
           for(int i=0;i<k;i++)if(find(P.begin(),P.end(),i)==P.end())extra.push_back(i);
           Dig a0{},b0{};
           auto assign=[&](auto recur,int i)->void{
             if(i==int(extra.size())){
               auto &A=opts(a,a0,d,ml);auto &B=opts(b,b0,6-k-d,mr);
               for(int v=0;v<256;v++)if(A[v])local[f][v]|=B;
               return;
             }
             recur(recur,i+1);
             for(int t=0;t<4;t++){
               auto &C=m.A[extra[i]][P[t]]?a0:b0;
               ++C[t];recur(recur,i+1);--C[t];
             }
           };
           assign(assign,0);

         }
       for(int f=0;f<8;f++)for(int i=0;i<256;i++)common[f][i]&=local[f][i];
      }
      for(int f=0;f<8;f++)for(int i=0;i<256;i++)total[f][i]|=common[f][i];
   }
   for(int f=0;f<8;f++){
    int good=0,count=0;
    for(int i=0;i<256;i++)for(int j=0;j<256;j++){
     if(((support(dig(i))|support(dig(j)))&required)!=required)continue;
     count++;
     if(total[f][i][j])good++;
     else if(argc>1)cout<<"OPEN "<<which<<' '<<f<<' '<<i<<' '<<j<<'\n';
    }
    cout<<"TOTAL "<<which<<' '<<f<<' '<<good<<' '<<count<<'\n';
   }
 }
}
