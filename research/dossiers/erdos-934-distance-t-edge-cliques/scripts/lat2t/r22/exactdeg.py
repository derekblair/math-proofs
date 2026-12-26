# Round 22 (my own): exact search over multigraphs b on K_6 with a prescribed degree vector B (sum_{Q containing i} b_Q = B_i),
# with b_Q >= L_Q, for one with sum (alpha_Q + b_Q)^2 >= need. DFS over the 15 pairs in lexicographic order.
# Bound: current + sum over the remaining pairs of (alpha + min(r_i, r_j))^2.
from g6_stage2 import PAIRS
LAST={}
for q,(i,j) in enumerate(PAIRS): LAST[i]=q; LAST[j]=q
def exists(alpha,L,B,need,cap_nodes=200000,leaf=None):
    r=list(B); nodes=[0]; bs=[0]*15
    exists.bs=bs
    def dfs(q,cur):
        nodes[0]+=1
        if nodes[0]>cap_nodes: return True   # undecided: report "survive" (conservative)
        if q==15:
            if not all(x==0 for x in r): return False
            return leaf(cur) if leaf else cur>=need
        bound=cur+sum((alpha[t]+min(r[a],r[b]))**2 for t,(a,b) in enumerate(PAIRS) if t>=q)
        if bound<need: return False
        i,j=PAIRS[q]
        hi=min(r[i],r[j]); lo=L[q]
        if LAST[i]==q: lo=max(lo,r[i])
        if LAST[j]==q: lo=max(lo,r[j])
        if lo>hi: return False
        for b in range(hi,lo-1,-1):
            r[i]-=b; r[j]-=b
            bs[q]=b
            ok=dfs(q+1,cur+(alpha[q]+b)**2)
            r[i]+=b; r[j]+=b
            if ok: return True
        return False
    return dfs(0,0)
