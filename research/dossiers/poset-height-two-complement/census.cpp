#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
using I = int64_t;
using A = std::array<int,4>;
const int ord[6][4]={{0,1,2,3},{0,2,1,3},{0,2,3,1},{2,0,1,3},{2,0,3,1},{2,3,0,1}};
int mode=0;
inline bool legal_order(const int* o){
  int pos[4];for(int i=0;i<4;i++)pos[o[i]]=i;
  return pos[0]<pos[3] && (mode!=2 || pos[2]<pos[1]);
}
I bin[100][5];
inline I C(int n,int k){return n<k?0:bin[n][k];}
inline I count_order(const A& ll,const A& uu,const int* p){
  int l[4]={ll[p[0]],ll[p[1]],ll[p[2]],ll[p[3]]},u[4]={uu[p[0]],uu[p[1]],uu[p[2]],uu[p[3]]};
  for(int i=1;i<4;i++) l[i]=std::max(l[i],l[i-1]);
  for(int i=2;i>=0;i--) u[i]=std::min(u[i],u[i+1]);
  if(l[0]>u[0]||l[1]>u[1]||l[2]>u[2]||l[3]>u[3])return 0;
  I a=u[0]-l[0]+1,b=u[1]-l[1]+1,c=u[2]-l[2]+1,d=u[3]-l[3]+1;
  I ab=C(u[0]-l[1]+1,2),bc=C(u[1]-l[2]+1,2),cd=C(u[2]-l[3]+1,2);
  return a*b*c*d-ab*c*d-a*bc*d-a*b*cd+C(u[0]-l[2]+1,3)*d+ab*cd+a*C(u[1]-l[3]+1,3)-C(u[0]-l[3]+1,4);
}
inline I count(const A& l,const A& u){I z=0;for(auto&p:ord)if(legal_order(p))z+=count_order(l,u,p);return z;}
inline bool balanced(I a,I e){return 3*a>=e&&3*a<=2*e;}
int classify(const A& l,const A& u){
  I e=0,p[4][4]={};
  for(auto&o:ord)if(legal_order(o)){I z=count_order(l,u,o);e+=z;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)p[o[i]][o[j]]+=z;}
  assert(e>0);
  for(int i=0;i<2;i++)for(int j=2;j<4;j++)if(balanced(p[i][j],e))return 1;
  A q{0,1,2,3};std::sort(q.begin(),q.end(),[&](int i,int j){return u[i]-l[i]>u[j]-l[j];});
  for(int i:q){if(u[i]==l[i])continue;int a=l[i],b=u[i];I f=e;
    while(a<b){int m=(a+b)/2;A v=u;v[i]=m;I t=count(l,v);
      if(balanced(t,e))return 2;
      if(3*t<e)a=m+1;else{b=m;f=t;}
    }
    A v=u;v[i]=a;f=count(l,v);if(balanced(f,e))return 2;
  }
  std::cerr<<"UNRESOLVED l=";for(int x:l)std::cerr<<x<<",";std::cerr<<" u=";for(int x:u)std::cerr<<x<<",";std::cerr<<" e="<<e<<"\n";return 0;
}
int main(int argc,char**argv){
  for(int n=0;n<100;n++){bin[n][0]=1;for(int k=1;k<=4;k++)bin[n][k]=k>n?0:(n==0?0:bin[n-1][k-1]+bin[n-1][k]);}
  mode=argc>1?std::atoi(argv[1]):1;
  assert(mode==1||mode==2);
  assert(count(A{0,0,0,0},A{0,0,0,0})==(mode==1?5:4));
  int start=argc>2?std::atoi(argv[2]):0,end=argc>3?std::atoi(argv[3]):(mode==1?22:20);
  I total=0,qbal=0,abal=0,no=0;
  for(int shard=start;shard<=end;shard++){
    I t=0,p=0,a=0,z=0;
    auto check=[&](A l,A u){int r=classify(l,u);t++;p+=r==1;a+=r==2;z+=r==0;};
    if(mode==1){
      int w0=shard;
      for(int side=0;side<2;side++)for(int w2=0;w2<=17;w2++)
      for(int x=side==0?0:1;x<=(side==0?w0:w2);x++){
        int l0=side==0?0:x,l2=side==0?x:0,u0=l0+w0,u2=l2+w2;
        for(int l1=l0;l1<=u2;l1++)
        for(int u1=std::max(l1,u0);u1<=l1+17;u1++)
        for(int l3=std::max(l0,l2);l3<=u1;l3++)
        for(int u3=std::max({l3,u0,u2,l1});u3<=l3+22;u3++)
          check(A{l0,l1,l2,l3},A{u0,u1,u2,u3});
      }
    }else{
      int u0=shard;
      for(int l2=0;l2<=u0;l2++)for(int u2=l2;u2<=l2+20;u2++)
      for(int l1=l2;l1<=std::max(u0,u2);l1++)
      for(int u1=std::max({l1,u0,u2});u1<=l1+20;u1++)
      for(int l3=l1;l3<=u1;l3++)
      for(int u3=std::max({l3,u0,u2});u3<=l3+20;u3++)
        check(A{0,l1,l2,l3},A{u0,u1,u2,u3});
    }
    total+=t;qbal+=p;abal+=a;no+=z;std::cout<<"MODE "<<mode<<" shard "<<shard<<" profiles "<<t<<" outsider "<<p<<" chain "<<a<<" unresolved "<<z<<std::endl;
  }
  std::cout<<"TOTAL "<<mode<<" "<<total<<" "<<qbal<<" "<<abal<<" "<<no<<std::endl;return no?2:0;
}
