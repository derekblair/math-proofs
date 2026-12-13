#!/usr/bin/env python3
"""Generate the 4-vertex case tree of K4D11.Cell43S (sparse (4,3)): every graph on w1..w4 with
<= 2 edges has a Hamiltonian 4-cycle with all steps non-adjacent (c4F) or exactly one adjacent
step a-b whose cycle-successor c is non-adjacent to a (c4P); >= 3 edges contradicts e_in <= 2."""
import itertools, sys
pairs=[(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
cycles=[[1,2,3,4],[1,3,2,4],[1,2,4,3]]
def key(a,b): return tuple(sorted((a,b)))
def nm(p): return f"a{p[0]}{p[1]}"
def nadj(a,b):
    p=key(a,b); return nm(p) if a<b else f"(fun h => {nm(p)} h.symm)"
def adj(a,b):
    p=key(a,b); return nm(p) if a<b else f"{nm(p)}.symm"
NE="h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34"
def ne(a,b): return f"h{min(a,b)}{max(a,b)}" if a<b else f"(Ne.symm h{min(a,b)}{max(a,b)})"
def nodup(c): return f"(by simp [{NE}])"
leaves=0
def leaf(asg):
    global leaves; leaves+=1
    E=[p for p in pairs if asg[p]]
    if len(E)>=3:
        e1,e2,e3=E[:3]
        def nep(p,q):
            # element of p not in q
            if p[1] not in q:
                return f"(sym2_ne_r {ne(p[1],q[0])} {ne(p[1],q[1])})"
            return f"(sym2_ne_l {ne(p[0],q[0])} {ne(p[0],q[1])})"
        args=' '.join(f"hw{p[0]} hw{p[1]} {nm(p)}" for p in (e1,e2,e3))
        return f"exact h3e (three_edges {args} {nep(e1,e2)} {nep(e1,e3)} {nep(e2,e3)})"
    for c in cycles:
        st=[key(c[i],c[(i+1)%4]) for i in range(4)]
        adjst=[i for i in range(4) if asg[st[i]]]
        if not adjst:
            m=' '.join(f"hw{x}" for x in c)
            nf=' '.join(nadj(c[i],c[(i+1)%4]) for i in range(4))
            n6=' '.join(f"(by omega : 6 ≤ (extNbrs C U w{x}).card)" for x in c)
            return f"exact c4F hC8 hC {m} {nodup(c)} {nf} {n6}"
        if len(adjst)==1:
            i=adjst[0]; r=c[i:]+c[:i]; a,b,cc,d=r
            if not asg[key(a,cc)]:
                m=' '.join(f"hw{x}" for x in r)
                return (f"exact c4P hC8 hC {m} {nodup(r)} {nadj(b,cc)} {nadj(cc,d)} {nadj(d,a)} "
                        f"{nadj(a,cc)} (hdeg _ hw{cc}) hn{a} hn{b} hn{cc} hn{d}")
            # try reversed orientation: cycle b a d c, adjacent step b-a, successor d
            if not asg[key(b,d)]:
                r2=[b,a,d,cc]; m=' '.join(f"hw{x}" for x in r2)
                return (f"exact c4P hC8 hC {m} {nodup(r2)} {nadj(a,d)} {nadj(d,cc)} {nadj(cc,b)} "
                        f"{nadj(b,d)} (hdeg _ hw{d}) hn{b} hn{a} hn{d} hn{cc}")
    raise Exception(f"no closure for {E}")
def rec(i,asg,ind):
    sp='  '*ind
    E=[p for p in pairs if asg.get(p)]
    if len(E)>=3 or i==6:
        full={p:asg.get(p,False) for p in pairs}
        # when pruned at 3 edges, undecided pairs default False (unused)
        return f"{sp}{leaf(full)}\n"
    p=pairs[i]
    a=dict(asg);a[p]=True; b=dict(asg);b[p]=False
    return (f"{sp}by_cases {nm(p)} : G.Adj w{p[0]} w{p[1]}\n{sp}· "+rec(i+1,a,ind+1).lstrip()
            +f"{sp}· "+rec(i+1,b,ind+1).lstrip())
out=rec(0,{},1)
sys.stdout.write(out)
sys.stderr.write(f"leaves={leaves}\n")
