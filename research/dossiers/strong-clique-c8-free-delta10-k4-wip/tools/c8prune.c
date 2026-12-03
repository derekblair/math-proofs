/* geng PRUNE hook (native, Neon review pending): reject graphs with a C8 through the newest vertex, and
   (if DENSE7 defined) graphs with a 7-vertex set containing the newest vertex spanning >= 18 edges.
   Both properties are hereditary for induced subgraphs, so pruning is exact. */
#include "gtools.h"
static int found;
static void dfs(graph *g,int start,int v,setword used,int len){
    if(found) return;
    setword nb=g[v];
    if(len==7){ if(nb & bit[start]) found=1; return; }
    setword cand=nb & ~used;
    while(cand){ int w=FIRSTBITNZ(cand); cand^=bit[w]; dfs(g,start,w,used|bit[w],len+1); if(found) return; }
}
int c8prune(graph *g,int n,int maxn){
    int s=n-1; found=0;
    if(n>=8) dfs(g,s,s,bit[s],0);
    if(found) return 1;
#ifdef DENSE7
    if(n>=7){
        /* choose 6 others among n-1 */
        int idx[6]; int m=n-1;
        for(int i=0;i<6;i++) idx[i]=i;
        while(1){
            setword S=bit[s]; for(int i=0;i<6;i++) S|=bit[idx[i]];
            int e=0; setword T=S;
            while(T){int v=FIRSTBITNZ(T);T^=bit[v]; e+=POPCOUNT(g[v]&S);}
            if(e/2>=18) return 1;
            int i=5; while(i>=0 && idx[i]==m-6+i) i--; if(i<0) break;
            idx[i]++; for(int j=i+1;j<6;j++) idx[j]=idx[j-1]+1;
        }
    }
#endif
    return 0;
}
