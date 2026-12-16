#include <bits/stdc++.h>
using namespace std;
long long choose_cap(int m,int j,int cap){
 j=min(j,m-j); long long c=1;
 for(int i=1;i<=j;i++){ c=c*(m-i+1)/i; if(c>=cap)return cap; }
 return c;
}
long long fill(int m,int g,int kinds,int count){
 long long sum=0;
 for(int z=g;z<=m&&count;z++){
  int a=min<long long>(count,choose_cap(m,z,count)*kinds); sum+=a*z;count-=a;
 }
 return count?1000000000:sum;
}
long long Ceil(long long a, long long b) { if(a<0)return a/b; return (a+b-1)/b; }
int main(int argc,char**argv){
 int lo=argc>1?atoi(argv[1]):13, hi=argc>2?atoi(argv[2]):158; long long total=0;
 for(int n=lo;n<=hi;n++){
  const int R=n+2,r=n+3,D=n+1;
  vector<int> g(R+1),minm(R+1);
  for(int a=1;a<=R;a++){while((a>(r-a)*(1<<g[a])))g[a]++;while(1+minm[a]+minm[a]*(minm[a]-1)/2<a)minm[a]++;}
  long long ct=0; int cells[2]={0,0};
  for(int b=3;b<=n-5;b++)for(int k=1;k<=4 && b+k<=n-4;k++)for(int attached:{0,1}){
   int l=b+k,w=attached?(b+1)/2:b,M=n-l-2;
   int need=max(2*R-8-2*(n-2)/3-b,2*R-6-b-l);
   for(int d=0;d<=n-b-1;d++){
    long long aa=max(d-1,0);if(aa*aa>(2*R+k+k*(n-l)*(n-l)/(4*R)))continue;
    int lb=max(1,D-d-r/(w-1));
    for(int U=lb;U<=R;U++)for(int V=lb;V<=U;V++){
     if(attached&&U+V>n-b)continue;
     if((w-1)*(D-d+2*r-U-V)>w*(r+3))continue;
     long long P=U*V, upperL=2LL*R*R-2*P;
     // At most one 00 row avoids the larger exceptional complement.
     int minsum=max(2,d-1+U+V-(r+2));
     if(minsum>n-l)continue;
     int avFullBound=min(D-d,(2*r-U-V+n-l)/2-max(d-1,0));
     if(avFullBound<0)continue;
     if(1LL*R*(aa*max(0LL,aa-k)+(D-d)*(g[U]+g[V])-avFullBound*((g[U]>0)+(g[V]>0)))>upperL)continue;
     if(max(0,minm[U]-1)+max(0,minm[V]-1)>M)continue;
     if((b-2)*P+k*(n-l)*(n-l)/4 < 1LL*R*need)continue;
     for(int u=1;u<=min(U,n-l-1);u++){
      const int ml=max(u-1,minm[U-u]);if(ml>M)continue;
      for(int v=max(1,minsum-u);v<=min(V,n-l-u);v++){
       if(ml+max(v-1,minm[V-v])>M)continue;
       long long p=u*v;
       if((b-2)*P+k*p<1LL*R*need)continue;
       long long upperB=(2LL*R+k)*R-2*P+k*p;
       if(aa*aa*R>upperB)continue;
       // All but at most one 00 B-avoider contain the all-or-nothing marker.
       long long activeFull=min({D-d,r-U+u-max(d-1,0),r-V+v-max(d-1,0)});
       if(activeFull<0)continue;
       long long active=(D-d)*(g[U]+g[V])-activeFull*((g[U]>0)+(g[V]>0));
       long long avoid=aa*max(0LL,aa-k);
       if((avoid+active)*R>upperL)continue;
       long long needX=(D-d)*g[U]-(g[U]>0)*activeFull;
       long long needY=(D-d)*g[V]-(g[V]>0)*activeFull;
       bool variablePossible=false;
       for(int mx=ml;mx<=M-max(v-1,minm[V-v]);mx++){
         int my=M-mx; // pad permitted; both cap-functions nondecrease
         int cx=max(0,min(r-V,r+2+mx-U-V));
         int cy=max(0,min(r-U,r+2+my-U-V));
         if(1LL*mx*cx>=needX && 1LL*my*cy>=needY){variablePossible=true;break;}
       }
       if(!variablePossible)continue;
       bool topPossible=false;
       int capD=min(r-U+u,r-V+v);
       if(!attached && d>=2) for(int e=0;e<=1;e++) for(int h=b-1;h<=b;h++) for(int o=0;o<=M;o++){
         int stuff=(h+k+o+2)/3;
         if((b-2)*P+k*p < 1LL*R*(2*R-8+stuff-2*h-k))continue;
         int maxFull=min<long long>(activeFull,(1LL*k*capD-k*(d-e)-1LL*max(k-2,0)*(D-d))/min(k,2));
         if(maxFull<1)continue;
         int gF=max(0,g[U]-1)+max(0,g[V]-1);
         int gN=g[U]+g[V];
         if(o<gF || o<d-1-e)continue;
         int avoidWidth=max({(e?3:0),d-1-e,3-k});
         if(o<avoidWidth)continue;
         long long bothAvoid=aa*avoidWidth;
         for(int f=1;f<=maxFull;f++){
          int nf=D-d-f, types=h==b?b+1:1;
          long long nfCost=fill(o,gN,k,nf);
          if(k==1 && g[U]==1 && g[V]==1 && nf>=4)nfCost=max(nfCost,2LL*nf+2);
          long long lower=bothAvoid+o+fill(o,gF,types,f-1)+nfCost;
          if(lower*R>upperL)continue;
          bool possibleWidth=false;
          for(int mx=ml;mx<=M-max(v-1,minm[V-v]);mx++) {
           for(int my=max(v-1,minm[V-v]);my<=M-mx;my++){
            int mc=M-mx-my;
            int cx=max(0,min(r-V,r+2+mx-U-V));
            int cy=max(0,min(r-U,r+2+my-U-V));
            int cc=r-min(U,V);
            int px=nf*g[U]+f*max(g[U]-1,0), py=nf*g[V]+f*max(g[V]-1,0);
            if(mx*cx<px||my*cy<py)continue;
            int ax=(cx<d-1)?0:min(mx,(mx*cx-px)/(d-1));
            int ay=(cy<d-1)?0:min(my,(my*cy-py)/(d-1));
            int ac=(cc<d-1)?0:mc;
            if(ax+ay+ac>=avoidWidth){possibleWidth=true;break;}
           }
           if(possibleWidth)break;
          }
          if(possibleWidth){topPossible=true;break;}
         }
       }
       if(!attached&&d>=2&&!topPossible)continue;
       if(ct++<5)cout<<"n,b,k,att,d,U,V,u,v "<<n<<" "<<b<<" "<<k<<" "<<attached<<" "<<d<<" "<<U<<" "<<V<<" "<<u<<" "<<v<<"\n";
       cells[attached]++;
      }
     }
    }
   }
  }
  total+=ct; if(ct)cout<<"TOTAL "<<n<<" "<<ct<<" atomic "<<cells[0]<<" attached "<<cells[1]<<endl;
 }
 cout<<"NESTED_TWO_REALIZED_EXACT "<<lo<<" "<<hi<<" residual "<<total<<"\n"; return total!=0;
}
