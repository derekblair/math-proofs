# Round 20 (my own): the four X_ov > 0 Stage-1 survivors at k = 3 (girth-6 regular, |E| = 1302).
# Again c_p2 = c_p3 = e = 0, so B_3(v) is a tree and each branch sends exactly 125 edges into N_4. Per branch i:
#   125 = A_i + (n4 - B_i) + n3good(i) + bad_i,
# so B_i - A_i = n4 - 125 + n3good(i) + bad_i, with spread(n3good) <= floor(T/3) (the r18 argument).
# Each (3,4,4) vertex has an f-vector with entries in {0,1,2}, so spread <= 2. We charge it as extra spread 2.
# A (2,3,3) vertex sits in V_2(Q) with f = (2,1) (extra spread 1) and sends 3 edges, not 4, into V_4(Q).
import sys
sys.path.insert(0,'../r18')
from reg8_exact import placements, compositions, PAIRS
from explore import parts
def L6e(a,e): return max(-(-e//2), e-a*(a-1)//2, 0)
def feasible(n2,n4,T,extra_spread,n233):
    D=T//3+extra_spread
    for part in parts(n2):
        if len(part)>15: continue
        for pl in placements(part):
            a=[pl.get(q,0) for q in range(15)]
            # Place the (2,3,3) vertices (if any) in occupied pairs, worst case; each lowers e_Q by 1.
            occ=[q for q in range(15) if a[q]]
            opts=[()] if n233==0 else [c for c in __import__('itertools').combinations_with_replacement(occ,n233) if all(c.count(q)<=a[q] for q in occ)]
            for c in opts:
                Lb=[L6e(a[q],4*a[q]-c.count(q)) if a[q] else 0 for q in range(15)]
                slack=n4-sum(Lb)
                if slack<0: continue
                A=[sum(a[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                for s in compositions(slack,15):
                    b=[Lb[q]+s[q] for q in range(15)]
                    B=[sum(b[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                    z=[B[i]-A[i] for i in range(6)]
                    if max(z)-min(z)<=D: return (a,b,c)
    return None
# (n2_total, n4, T_max, extra spread, #(2,3,3)), taken from the s2probe output; T_max = e34+e35+e36+Q3_bad, Q3_bad = 2 per (3,4,4).
cases=[(7,15,2+2,2,0),(8,16,0+2,2,0),(7,14,0+4,4,0),(8,16,1,1,1)]
for cs in cases:
    r=feasible(*cs); print(cs,"->","FEASIBLE "+str(r) if r else "INFEASIBLE")
