# Round 20 (my own): run the g6_balance feasibility test on neon28's 276 k = 4 survivors (girth-6, |E| = 1299)
# that have c_p2 = c_p3 = e = 0 (B_3(v) a tree). Every vertex that is not of type (2,2,2), (3,3,3) or (4,4,4)
# is charged as extra balance spread (its largest f-entry, minus 1 if it is modelled in A or B).
import pickle, sys
from collections import Counter
from g6_balance import feasible
S=pickle.load(open('surv4.pkl','rb')); fmax=3
res=Counter(); undecided=[]
for p,ev in S:
    if (p['cp2'],p['cp3'],p['e'])!=(0,0,0): res['skip(cp/e>0)']+=1; continue
    e15,e16,e24,e25,e26,e34,e35,e36,e44,e45,e46,e55,e56,e66=p['edges']
    ql=[4]*p['n222']; n4=0; extra=p['n111']; Q3b=0
    for (k,m,w,md,c),cnt in p['nonfree']:
        mf=min(fmax,w-k+1)
        if k==2: ql+= [6-m]*cnt; extra+=cnt*(mf-1)
        elif k==4: n4+=cnt; extra+=cnt*(mf-1)
        elif k==3: Q3b+=cnt*(6-m); extra+=cnt*mf
        else: extra+=cnt*mf
    T=e34+e35+e36+Q3b; D=T//3+extra
    ok=feasible(len(ql),n4,D,ql,e25+e26)
    res['feasible' if ok else 'INFEASIBLE']+=1
print(dict(res))
