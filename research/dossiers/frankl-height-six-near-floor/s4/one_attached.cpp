#include <cmath>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
int n,R,r; 
int root(int z){int j=sqrt(z);while((j+1)*(j+1)<=z)j++;while(j*j>z)j--;return j;}
int lowerS(int b,int h,int d){return max(2, 3*R-d-(b*r+h+2)/(b-1));}
int lowerSA(int b,int h,int d){int w=(b+1)/2;return max(2,3*R-d-(w*r+h+2)/(w-1));}
int lowerUA(int b,int d){int w=(b+1)/2;return max(1,R-d-r/(w-1));}
int lowerU(int b,int d){return max(1,R-d-r/(b-1));}
int upperD(int b,int c){return min(n-b-1, 1+root(c*(R+1)));}
int cap(int m){return 1+m*(m+1)/2;}
int need(int u){int m=0;while(cap(m)<u)m++;return m;}
int g(int u){for(int i=0;i<15;i++)if(u<=(r-u)*(1<<i))return i;return 15;}
bool occurrence(int size,int extra,int u,int v,int d,bool attached){
  int M=n-size-2, gu=g(u),gv=g(v);
  int xlower=attached?u-1:need(u),ylower=attached?v-1:need(v);
  for(int x=xlower;x<=M-ylower;x++){
    int kx=x*max(0,r+1-u-v+(attached?1:x));
    if((R-d)*gu>kx+min(x,extra))continue;
    for(int y=ylower;y<=M-x;y++){
      int ky=y*max(0,r+1-u-v+(attached?1:y));
      if((R-d)*gv>ky+min(y,extra))continue;
      if((R-d)*(gu+gv)<=kx+ky+min(x+y,extra))return true;
    }
  }
  return false;
}
bool top(int B,int C,int dB,int dC,int h){
  int lB=lowerUA(B,dB),lC=lowerU(C,dC);
  int sB=lowerSA(B,h,dB),sC=lowerS(C,h,dC);
  if(sB>n-B)return false;
  int64_t maxPB=(n-B)*(n-B)/4;
  int64_t maxWC=(2*R+B)*R+(B-2)*maxPB;
  int64_t rem=maxWC-(int64_t)R*(dC>0?(dC-1)*(dC-1):0);
  if(rem<0)return false;
  int G=(int)min<int64_t>(30,rem/(R*(R-dC)));
  int sumLim=0,pLim=0;
  for(int i=0;i<=G;i++){
    int64_t a=1LL<<i,b=1LL<<(G-i);
    int u=min<int64_t>(R,r*a/(1+a)),v=min<int64_t>(R,r*b/(1+b));
    sumLim=max(sumLim,u+v);pLim=max(pLim,u*v);
  }
  if(sC>sumLim)return false;
  int EL=R-4+(max(5,B+C-3-h)+2)/3;
  if((EL+R-B-C)*(int64_t)R>(B-2)*maxPB+(C-2)*(int64_t)pLim)return false;

  if(sB+sC>3*R || lB+lC>R) return false;
  lB=max(lB,sB-R);lC=max(lC,sC-R);
  if(lB+lC>R)return false;  
  int ob=(dB>1?min(n-B-C+h-2,2*R/(dB-1)):n-B-C+h-2);
  int oc=(dC>1?min(n-B-C+h-2,2*R/(dC-1)):n-B-C+h-2);
  if(ob<0||oc<0)return false;
  for(int tb=0;tb<2;tb++)for(int tc=0;tc<2;tc++){
    if((tb&&!dB)||(tc&&!dC))continue;
    if(!tb && !tc && (dB!=dC || (dB>0&&(dB-1)*(dB-1)>2*R)))continue;
    if(!tb && tc && dB>1)continue;
    if(!tc && tb && dC>1)continue;
    int ub=R,uc=R;
    if(tb)uc=min(uc,r-max(0,dB-1-ob));
    if(tc)ub=min(ub,r-max(0,dC-1-oc));
    if(lB>ub||lC>uc||sB>2*ub||sC>2*uc||sB+sC>R+ub+uc)continue;
    int lb=max(lB,sB-ub),lc=max(lC,sC-uc);
    if(lb+lc>R||(lb-1)+(max(lb,sB-(R-lc))-1)>n-B-2||need(lc)+need(max(lc,sC-(R-lb)))>n-C-2)continue;
    if((tb?max(0,dB-1):0)*2*g(lc)+(tc?max(0,dC-1):0)*2*g(lb)>2*R)continue;
    if(tb&&tc){
      int I=min(ob,oc);
      if(dB+dC>3) I=min(I, 2*R/(dB+dC-3));
      if((1+max(0,dB-2-I))*(1+max(0,dC-2-I))>R)continue;
    }
    int UBes=ub*(R-lc),UCes=uc*(R-lb);
    UBes=min(UBes,ub*ub);UCes=min(UCes,uc*uc);
    if((dB-1)*(dB-1)*(dB>0)*R > 2*R*R+C*R+(C-2)*UCes)continue;
    if((dC-1)*(dC-1)*(dC>0)*R > 2*R*R+B*R+(B-2)*UBes)continue;
    if(2*g(lb)*(R-dB)+(dB-1)*(dB-1)*(dB>0)+max(0,R-dB-dC)*max(0,C-1-h-2*g(lb))> 2*R+C+(C-2)*UCes/R)continue;
    if(2*g(lc)*(R-dC)+(dC-1)*(dC-1)*(dC>0)+max(0,R-dB-dC)*max(0,B-2-h-2*g(lc))> 2*R+B+(B-2)*UBes/R)continue;
    // Vaughan E >= n-2. Max possible weighted product along disjoint side.
    int64_t WP=(int64_t)(B-2)*UBes+(int64_t)(C-2)*UCes;
    int64_t WP2=(int64_t)(B-2)*ub*lb+(int64_t)(C-2)*uc*min(uc,R-lb);
    int64_t WP3=(int64_t)(B-2)*ub*min(ub,R-lc)+(int64_t)(C-2)*uc*lc;
    // piecewise-linear interior breakpoints if either side hits its cap
    auto product=[&](int u){return (int64_t)(B-2)*ub*min(ub,u)+(int64_t)(C-2)*uc*min(uc,R-u);};
    int64_t WPl=max({WP2,WP3,product(clamp(ub,lb,R-lc)),product(clamp(R-uc,lb,R-lc))});
    if((int64_t)(R-4+(max(5,B+C-3-h)+2)/3+R-B-C)*R>min(WP,WPl))continue;

    int E=R-4+(max(5,B+C-3-h)+2)/3;
    for(int xb=lb;xb<=min(ub,R-lc);xb++)for(int xc=lc;xc<=min(uc,R-xb);xc++){
      int yb0=max(lb,sB-xb),yc0=max(lc,sC-xc);
      if(yb0>ub||yc0>uc)continue;
      if((xb-1)+(yb0-1)>n-B-2||need(xc)+need(yc0)>n-C-2)continue;
      if((int64_t)(E+R-B-C)*R>(int64_t)(B-2)*xb*ub+(int64_t)(C-2)*xc*uc)continue;
      for(int yb=yb0;yb<=min(ub,n-B-xb);yb++)for(int yc=yc0;yc<=uc;yc++){
        if((xb-1)+(yb-1)>n-B-2||need(xc)+need(yc)>n-C-2)continue;
        if(yb+yc>R+cap(n-B-C+h-2))continue;
        if(yb+yc>R && max(xb-1,need(xc))+need(yb+yc-R)>n-B-C+h-2)continue;
        if(yb+yc>R && max(xb-1,need(xc))+(yb+yc-R-1)>n-B-C+h-2 && (yb!=yc || max(xb-1,need(xc))+need(yb)>n-B-C+h-2))continue;
        if(yb+yc>R){
          bool possible=false;
          for(int equal=0;equal<2;equal++){
            if(equal && yb!=yc)continue;
            if(equal && !tb && !tc && dB>max(r-xb-xc,r-yb))continue;
            if(equal && !tb && !tc && dB>0 && max(r-xb-xc,r-yb)<=dB && R-dB+max(xb,(B-2-h>0?xc:0))>r)continue;
            int low=equal?need(yb):yb+yc-R-1;
            int high=n-B-C+h-2-max(xb-1,need(xc));
            for(int m=max(0,low);m<=high;m++){
              int omitB=equal?(C-h):n-B-2-(xb-1)-m;
              int omitC=equal?(B-h):n-C-2-need(xc)-m;
              int GB=max(0,g(yb)-omitB),GC=max(0,g(yc)-omitC);
              // In equal mode omissions of C\B and B\C are also
              // available to F00 rows, but any F00 C-avoider does not use C\B.
              if(equal){
                if((tc?max(0,dC-1):0)*g(yb)+(tb?max(0,dB-1):0)*g(yc)>m*max(0,r-xb-xc-1))continue;
              }
              if(max((R-dB)*GB,(R-dC)*GC)>m*(r-xb-xc))continue;
              possible=true;
            }
          }
          if(!possible)continue;
        }
        int qb=g(xb)+g(yb),qc=g(xc)+g(yc);
        if(!occurrence(B,C-h,xb,yb,dB,true) || !occurrence(C,B-h,xc,yc,dC,false))continue;
        if((tb?max(0,dB-1):0)*qc+(tc?max(0,dC-1):0)*qb>2*R)continue;
        if((int64_t)(E+R-B-C)*R>(int64_t)(B-2)*xb*yb+(int64_t)(C-2)*xc*yc)continue;
        if((int64_t)(qb*(R-dB)+(dB-1)*(dB-1)*(dB>0)+max(0,R-dB-dC)*max(0,C-1-h-qb))*R>
            (int64_t)(2*R+C)*R+(int64_t)(C-2)*xc*yc)continue;
        if((int64_t)(qc*(R-dC)+(dC-1)*(dC-1)*(dC>0)+max(0,R-dB-dC)*max(0,B-2-h-qc))*R>
            (int64_t)(2*R+B)*R+(int64_t)(B-2)*xb*yb)continue;

        int R1=R-1;
        int64_t pb=xb*yb,pc=xc*yc;
        int64_t qpb=(xb-1)*(yb-1),qpc=(xc-1)*(yc-1);
        if((int64_t)(3*R+E)*R1>(int64_t)(2*R1+2*B+C)*R1+(B-2)*qpb+(C-2)*pc)continue;
        if((int64_t)(3*R+E)*R1>(int64_t)(2*R1+B+2*C)*R1+(B-2)*pb+(C-2)*qpc)continue;
        if((int64_t)(qb*(R-dB)+(dB-1)*(dB-1)*(dB>0)+max(0,R-dB-dC)*max(0,C-1-h-qb))*R1>
            (int64_t)(2*R1+C)*R1+(C-2)*pc)continue;
        if((int64_t)(qc*(R-dC)+(dC-1)*(dC-1)*(dC>0)+max(0,R-dB-dC)*max(0,B-2-h-qc))*R1>
            (int64_t)(2*R1+B)*R1+(B-2)*pb)continue;
        if((int64_t)((tb?max(0,dB-1):0)*qc+(tc?max(0,dC-1):0)*qb)>2*R1)continue;
        static long long ct=0;
        if(ct++<10)printf("w %d %d %d %d %d %d %d %d %d %d %d\n",n,B,C,dB,dC,xb,yb,xc,yc,tb,tc);
        return true;
      }
    }
  }
  return false;
}
int main(int argc,char** argv){
 int LO=argc>1?atoi(argv[1]):13, HI=argc>2?atoi(argv[2]):1023;
 long long cnt=0,bc=0;
 for(n=LO;n<=HI;n++){
  R=n+1;r=n+2;long long hits=0,cells=0;
  for(int B=3;B<=n-4;B++)for(int C=3;C+B<=n-1;C++)for(int h=0;h<=1;h++){
    if(B+C-h>n-2 || (B>=5 && n>=100) || (B<=4 && (C==3 || n>=64)))continue;
    int ub=upperD(B,C),uc=upperD(C,B);
    int S=max(0,lowerSA(B,h,0)+lowerS(C,h,0)-3*R);
    int dBmin=max(0,lowerSA(B,h,0)-(n-B));
    if(dBmin>ub)continue;
    if(ub+uc<S)continue;
    if((lowerUA(B,ub)-1)*2>n-B-2||need(lowerU(C,uc))*2>n-C-2)continue;
    int minCap=R;
    if(S>2*(1+root(2*R)) && S>3){
      int I=2*R/(S-3);
      int factor=max(1,(S+1)/2-1-I);
      minCap=max(1,I+1+R/factor);
      if(S-minCap>max(ub,uc))continue;
      auto viable=[&](int small,int up,bool smallAttached){
        int large=S-minCap;
        if(large>up)return false;
        if(large<=1)return true;
        int outside=min(n-B-C+h-2,2*R/(large-1));
        return large-1-outside <= 1+minCap+r/(smallAttached?(small+1)/2-1:small-1);
      };
      if(!viable(C,ub,false) && !viable(B,uc,true))continue;
    }
    bool hit=false;
    for(int dB=max(dBmin,S-uc);dB<=ub;dB++)for(int dC=max(0,S-dB);dC<= (dB<=minCap? uc : min(uc,minCap));dC++){
      if(top(B,C,dB,dC,h)){if(hits<1)printf("sample %d %d %d %d %d\n",n,B,C,dB,dC);hits++;hit=true;}
    }
    if(hit)cells++;
  }
  cnt+=hits;bc+=cells;
  if(hits || n%100==0)printf("%d %lld %lld\n",n,hits,cells),fflush(stdout);
 }
 printf("total %lld %lld\n",cnt,bc);
}
