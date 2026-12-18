import sys, json
sys.dont_write_bytecode=True
sys.path.insert(0,'/workspace/research/STRC6')
import cegar_d4 as cg
def maxO(D,T,r0):
    B=D*(r0-2)+1-T
    if B<0: return None
    best=-1
    for a in range(B+1):
        b=(D-1)*(r0-2)-2*a
        if b<0: continue
        x=min(D-2,a)
        for k in range(1,b+2):
            best=max(best,min(b//k, D+1+(D-3)*(x+k)))
    return best
def cells(D,T):
    out=[]
    lo_hs=-(-2*T//D)
    for r0 in range(2,2*D+1):
        if T> D*(r0-2)+1 or T>(D-1)*r0+1: continue
        mo=maxO(D,T,r0)
        if mo is None or mo<0: continue
        hi=min(r0+mo, r0+(D-1)*(r0-2))
        lo=max(r0,lo_hs)
        ns=[n for n in range(lo,hi+1) if not (r0==2*D and D%2==1 and n%2)]
        out.append((r0,lo,hi,len(ns)))
    return out
D,T=int(sys.argv[1]),int(sys.argv[2])
cs=cells(D,T); tot=sum(c[3] for c in cs)
print(f"D={D} T={T} cells={tot}")
for r0,lo,hi,c in cs:
    cl,nv=cg.cnf_gen(hi,r0,D,T)
    cl2,nv2=cg.cnf_gen(lo,r0,D,T)
    print(f" r0={r0:2d} n={lo}..{hi} cells={c:3d}  base_cnf(n=hi): vars={nv} clauses={len(cl)}  (n=lo: {nv2}/{len(cl2)})")
