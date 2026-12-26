# Round 20 (my own): a fast, exact feasibility test for the girth-6 balance + no-C4 conditions, at roots with
# c_p2 = c_p3 = e = 0 (B_3(v) is a tree, so 125 edges leave each branch into N_4).
# Given an assignment a_Q of V_2-class vertices to pairs and lower bounds L_Q on b_Q, write b = L + s with s >= 0,
# sum s = slack. S_i = sum_{Q containing i} s_Q is the degree sequence of a loopless multigraph on 6 vertices with
# `slack` edges. Such a sequence is realisable iff sum S = 2*slack and max S_i <= slack.
# Feasible iff, for some integer t, each z_i = c_i + S_i lies in [t, t + D], where c_i = BL_i - A_i.
import itertools
PAIRS=list(itertools.combinations(range(6),2))
def parts(n,hi=None,minpart=1):
    hi=n if hi is None else hi
    if n==0: yield (); return
    for x in range(min(n,hi),minpart-1,-1):
        for r in parts(n-x,x,minpart): yield (x,)+r
def place(part):
    from collections import Counter
    vals=sorted(Counter(part).items())
    def rec(i,used):
        if i==len(vals): yield {}; return
        v,c=vals[i]
        for comb in itertools.combinations([q for q in range(15) if q not in used],c):
            for rest in rec(i+1,used|set(comb)):
                d=dict(rest); d.update({q:v for q in comb}); yield d
    yield from rec(0,frozenset())
def Lb(a,e): return max(-(-e//2), e-a*(a-1)//2, 0) if a else 0
def sfeas(c,slack,D):
    lo_t=min(c)-D-0; hi_t=max(c)+slack+1
    for t in range(lo_t,hi_t+1):
        lo=[max(0,t-ci) for ci in c]; hi=[min(slack,t+D-ci) for ci in c]
        if any(l>h for l,h in zip(lo,hi)): continue
        if sum(lo)<=2*slack<=sum(hi): return True
    return False
def feasible(n2,n4,D,qlist=None,dtot=0):
    """qlist: multiset of edge counts q_x = 6 - m for the V_2 vertices (default all 4).
       dtot: number of V_2 edges going to V_5/V_6 instead (worst case: spread freely over occupied pairs)."""
    qlist=sorted(qlist if qlist is not None else [4]*n2)
    for part in parts(n2):
        if len(part)>15: continue
        for pl in place(part):
            a=[pl.get(q,0) for q in range(15)]; occ=[q for q in range(15) if a[q]]
            # Worst case for feasibility: the q-values that minimise e_Q. Reducing L only helps feasibility, so we
            # take e_Q >= sum over the a_Q smallest q's... For safety, enumerate the assignment of q-values to pairs.
            for qassign in set(assign_q(qlist,[a[q] for q in occ])):
                for dv in comp(dtot,len(occ)):
                    L=[0]*15
                    for t,q in enumerate(occ): L[q]=Lb(a[q],max(0,qassign[t]-dv[t]))
                    slack=n4-sum(L)
                    if slack<0: continue
                    A=[sum(a[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                    BL=[sum(L[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                    if sfeas([BL[i]-A[i] for i in range(6)],slack,D): return True
    return False
def comp(total,slots):
    if slots==0: yield () if total==0 else None; return
    if slots==1: yield (total,); return
    for x in range(total+1):
        for r in comp(total-x,slots-1): yield (x,)+r
def assign_q(qlist,sizes):
    # All ways to split the multiset qlist into groups of the given sizes; returns a tuple of group sums.
    if not sizes: yield (); return
    for grp in set(itertools.combinations(qlist,sizes[0])):
        rest=list(qlist)
        for g in grp: rest.remove(g)
        for r in assign_q(rest,sizes[1:]): yield (sum(grp),)+r
if __name__=="__main__":
    # Regression against g6_k3_stage2*.py (k = 3); there D includes the extra spread.
    for n2,n4,D,ql in [(7,16,1,None),(8,17,0,None),(8,17,0,None),(9,18,0,None),(7,15,1+2,None),(8,16,0+2,None),(7,14,1+4,None),(8,16,0+1,[4]*7+[3])]:
        print(n2,n4,D,"feasible" if feasible(n2,n4,D,ql) else "INFEASIBLE")
    print("sanity",feasible(3,12,0),feasible(6,24,0))
