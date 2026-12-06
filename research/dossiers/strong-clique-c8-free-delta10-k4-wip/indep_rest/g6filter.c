#include <stdio.h>
#include <string.h>
static int n; static unsigned adj[16];
static int cyc_len(int len){ // exists cycle of exactly len vertices
  // start s = smallest vertex
  for(int s=0;s<n;s++){
    // DFS
    int stack_v[16]; unsigned vis[16]; int top=0; unsigned cand[16];
    stack_v[0]=s; vis[0]=1u<<s; cand[0]=adj[s]&~((2u<<s)-1)&~(1u<<s); top=0;
    // iterative
    while(top>=0){
      int cur=stack_v[top];
      if(top==len-1){ if((adj[cur]>>s)&1) return 1; top--; continue; }
      if(!cand[top]){ top--; continue; }
      int w=__builtin_ctz(cand[top]); cand[top]&=cand[top]-1;
      top++; stack_v[top]=w; vis[top]=vis[top-1]|(1u<<w);
      cand[top]=adj[w]&~vis[top]&~((1u<<s)-1); // only vertices >= s
    }
  }
  return 0;
}
int main(){
  char line[256]; long tot=0,c8free=0,long_=0;
  while(fgets(line,256,stdin)){
    if(line[0]=='>')continue;
    n=line[0]-63; memset(adj,0,sizeof adj);
    int k=0,bit=0; const char*p=line+1;
    int bits[200],nb=0; for(;*p&&*p!='\n';p++){int v=*p-63; for(int i=5;i>=0;i--) bits[nb++]=(v>>i)&1;}
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ if(bits[k++]){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    tot++;
    if(cyc_len(8)) continue;
    c8free++;
    for(int l=9;l<=n;l++) if(cyc_len(l)){ long_++; printf("COUNTEREXAMPLE %s",line); break; }
  }
  printf("n=%d total=%ld c8free=%ld c8free_with_cycle_ge9=%ld\n",n,tot,c8free,long_);
}
