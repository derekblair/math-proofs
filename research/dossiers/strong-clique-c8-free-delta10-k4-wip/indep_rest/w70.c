#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int adj[7]; int pid[7][7]; int npair; int pa[21],pb[21];
typedef struct {int k; int ids[5];} Pat;
Pat pats[200000]; int npat;
static int seen_hash_cnt;
int cap[7], need;
long long total=0, nopen=0;
int nv_[7];
static int hall_ok(int *v,int k){ // sort ascending, v[i]>=i+1
  int t[5]; for(int i=0;i<k;i++)t[i]=v[i];
  for(int i=1;i<k;i++){int x=t[i],j=i-1;while(j>=0&&t[j]>x){t[j+1]=t[j];j--;}t[j+1]=x;}
  for(int i=0;i<k;i++) if(t[i]<i+1) return 0; return 1;
}
static void addpat(int k,int*ids){
  // dedupe: sort ids
  int t[5]; memcpy(t,ids,k*sizeof(int));
  for(int i=1;i<k;i++){int x=t[i],j=i-1;while(j>=0&&t[j]>x){t[j+1]=t[j];j--;}t[j+1]=x;}
  for(int p=0;p<npat;p++) if(pats[p].k==k && !memcmp(pats[p].ids,t,k*sizeof(int))) return;
  pats[npat].k=k; memcpy(pats[npat].ids,t,k*sizeof(int)); npat++;
}
int perm[7],used[7];
static void gen(int *sub,int k,int depth){
  if(depth==k){
    if(perm[1]>perm[k-1]) return;
    int ids[5],f=0;
    for(int i=0;i<k;i++){int a=perm[i],b=perm[(i+1)%k]; if(!((adj[a]>>b)&1)){ if(f<5) ids[f]=pid[a<b?a:b][a<b?b:a]; f++; }}
    if(k+f==8) addpat(f,ids);
    return;
  }
  for(int i=1;i<k;i++) if(!used[i]){used[i]=1;perm[depth]=sub[i];gen(sub,k,depth+1);used[i]=0;}
}
static int closed(int *n){
  int r[21]; for(int p=0;p<npair;p++){int m=n[pa[p]]<n[pb[p]]?n[pa[p]]:n[pb[p]]; r[p]=m-2<0?0:m-2;}
  for(int q=0;q<npat;q++){
    int v[5]; for(int i=0;i<pats[q].k;i++) v[i]=r[pats[q].ids[i]];
    if(hall_ok(v,pats[q].k)) return 1;
  }
  return 0;
}
int gi;
static void rec(int i,int left,int*n){
  if(i==7){ if(left==0){ total++; if(!closed(n)){nopen++; printf("OPEN g=%d n=",gi); for(int j=0;j<7;j++)printf("%d ",n[j]); printf("\n");} } return; }
  int rest=0; for(int j=i+1;j<7;j++) rest+=cap[j];
  for(int x=0;x<=cap[i]&&x<=left;x++){ if(rest<left-x) continue; n[i]=x; rec(i+1,left-x,n); }
}
int main(){
  int ng; scanf("%d",&ng);
  npair=0; for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){pid[a][b]=npair;pa[npair]=a;pb[npair]=b;npair++;}
  for(gi=0;gi<ng;gi++){
    int e2=0; for(int i=0;i<7;i++){scanf("%d",&adj[i]); e2+=__builtin_popcount(adj[i]);}
    int F=21-e2/2; need=29+F; int sc=0;
    for(int i=0;i<7;i++){cap[i]=10-__builtin_popcount(adj[i]); sc+=cap[i];}
    if(sc<need) continue;
    npat=0;
    for(int k=4;k<=7;k++){
      int cnt=0; 
      // all k-subsets
      for(int mask=0;mask<128;mask++) if(__builtin_popcount(mask)==k){
        int sub[7],c=0; for(int i=0;i<7;i++) if((mask>>i)&1) sub[c++]=i;
        memset(used,0,sizeof used); perm[0]=sub[0]; gen(sub,k,1);
      }
    }
    int n[7]; rec(0,need,n);
  }
  printf("TOTAL vectors %lld open %lld\n",total,nopen);
}
