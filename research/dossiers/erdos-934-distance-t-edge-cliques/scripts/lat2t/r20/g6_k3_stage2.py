# Round 20 (my own): independent Stage 2 for the four X_ov = 0 Stage-1 survivors of neon28's R10 at k = 3
# (girth-6 regular, |E| = 1302). All four have c_p2 = c_p3 = e = 0 and X_ov = 0, so B_3(v) is a tree and every
# x in N_4 has k = m = w. That means my r18 balance argument applies unchanged: it is a degree count with 125 edges
# per branch, F2 complementarity and ||U_r| - |W_r|| <= T_r/3, and none of it uses girth >= 8.
# The r18 Mantel bound is NOT valid at girth 6, so I replace it with the no-C4 bound only:
#   b_Q >= max(ceil(e_Q/2), e_Q - C(a_Q,2)), with e_Q = 4 a_Q.
# Test: is there any placement (a_Q, b_Q) on the 15 pairs with sum a = n2, sum b = n4, b_Q >= L6, and
# spread_i(B_i - A_i) <= D = floor(T/3)? If not, the profile is infeasible.
import itertools, sys
sys.path.insert(0,'../r18')
from reg8_exact import placements, compositions, PAIRS
from explore import parts
def L6(a): e=4*a; return max(-(-e//2), e-a*(a-1)//2)
def feasible(n2,n4,T):
    D=T//3
    for part in parts(n2):
        if len(part)>15: continue
        need=sum(L6(x) for x in part)
        if need>n4: continue
        for pl in placements(part):
            a=[pl.get(q,0) for q in range(15)]; Lb=[L6(a[q]) if a[q] else 0 for q in range(15)]
            A=[sum(a[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
            slack=n4-sum(Lb)
            for s in compositions(slack,15):
                b=[Lb[q]+s[q] for q in range(15)]
                B=[sum(b[q] for q in range(15) if i in PAIRS[q]) for i in range(6)]
                z=[B[i]-A[i] for i in range(6)]
                if max(z)-min(z)<=D: return (a,b)
    return None
# (n2, n4, T = e34 + e35 + e36 + Q3_bad) for the four survivors, taken from the s2probe output (round 20).
for n2,n4,T in [(7,16,4),(8,17,2),(8,17,0),(9,18,0)]:
    print("n2",n2,"n4",n4,"T",T,"->", "FEASIBLE "+str(feasible(n2,n4,T)) if feasible(n2,n4,T) else "INFEASIBLE")
