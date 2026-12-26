// [HP] Hypergraph for "signed-support" caps in F3^n: unions of orbits of the sign-change group.
// Vertex (B,c): B subset of [n]; c=0 all signings of B (2^|B| pts), c=1/2 signings with product +1/-1 (2^(|B|-1) pts).
// Three points with supports B1,B2,B3 can sum to 0 iff every coordinate lies in 0,2 or 3 of the B's; then
// B3=(B1^B2)|C, C subset of B1&B2. Parities: T=C coords (all three, equal sign s), P_jk coords (opposite signs).
#include <stdio.h>
#include <stdlib.h>
static int n; static FILE*fo; static long ne=0;
static void emit2(int a,int b){ if(a>b){int t=a;a=b;b=t;} fprintf(fo,"2 %d %d\n",a,b); ne++; }
static void emit3(int a,int b,int c){ fprintf(fo,"3 %d %d %d\n",a,b,c); ne++; }
int main(int argc,char**argv){ n=atoi(argv[1]); fo=fopen(argv[2],"w"); int NB=1<<n; int nv=3*NB;
  fprintf(fo,"%-30s\n",""); // placeholder header line
  for(int B=0;B<NB;B++){ int k=__builtin_popcount(B); fprintf(fo,"%d %d %d ", 1<<k, k?1<<(k-1):0, 0); }
  fprintf(fo,"\n");
  for(int B=1;B<NB;B++){ emit2(3*B,3*B+1); emit2(3*B,3*B+2); }
  for(int B1=0;B1<NB;B1++) for(int B2=B1;B2<NB;B2++){ int I=B1&B2; int X=B1^B2;
    for(int C=I;;C=(C-1)&I){ int B3=X|C;
      if(B3>=B2){ int T=C; int P12=I&~C, P13=B1&~B2&B3? (B1&B3&~B2):0, P23=(B2&B3&~B1);
        P13=B1&B3&~B2;
        if(!(B1==B2&&B2==B3)){
          // distinctness for equal supports
          int ok=1; if(B1==B2&&!P12) ok=0; if(B1==B3&&!P13) ok=0; if(B2==B3&&!P23) ok=0;
          if(ok){ int pc12=__builtin_popcount(P12)&1, pc13=__builtin_popcount(P13)&1, pc23=__builtin_popcount(P23)&1;
            // achievable parities: pi1=a*b12*b13*c1, pi2=a*b12'*b23*c2, pi3=a*b13'*b23'*c3 with fixed c from minus placement
            // place minus on the later set: c1=+1, c2=(-1)^|P12|, c3=(-1)^(|P13|+|P23|)
            int ach[8]={0}; int ha=T!=0,h12=P12!=0,h13=P13!=0,h23=P23!=0;
            for(int a=0;a<=ha;a++)for(int b12=0;b12<=h12;b12++)for(int b13=0;b13<=h13;b13++)for(int b23=0;b23<=h23;b23++){
              int p1=a^b12^b13, p2=a^b12^b23^pc12, p3=a^b13^b23^pc13^pc23; ach[p1|(p2<<1)|(p3<<2)]=1; }
            for(int c1=0;c1<3;c1++)for(int c2=0;c2<3;c2++)for(int c3=0;c3<3;c3++){
              int v1=3*B1+c1,v2=3*B2+c2,v3=3*B3+c3;
              if((B1==B2&&c1!=c2)||(B1==B3&&c1!=c3)||(B2==B3&&c2!=c3)) continue; // same support, different class: pair-excluded
              if(B1==0&&c1) continue; if(B2==0&&c2) continue;
              int feas=0; for(int m=0;m<8;m++) if(ach[m]){ int p1=m&1,p2=(m>>1)&1,p3=(m>>2)&1;
                if((c1==0||(c1==1&&!p1)||(c1==2&&p1))&&(c2==0||(c2==1&&!p2)||(c2==2&&p2))&&(c3==0||(c3==1&&!p3)||(c3==2&&p3))){feas=1;break;} }
              if(!feas) continue;
              if(v1==v2&&v2==v3) { fprintf(stderr,"self-line vertex %d\n",v1); continue; }
              if(v1==v2) emit2(v1,v3); else if(v2==v3||v1==v3) emit2(v1,v2); else emit3(v1,v2,v3); } } } }
      if(C==0) break; } }
  rewind(fo); fprintf(fo,"%d %ld",nv,ne); fclose(fo); fprintf(stderr,"n=%d nv=%d ne=%ld\n",n,nv,ne); return 0; }
