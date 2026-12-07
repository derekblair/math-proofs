# Round 26: count-level MILP for the hard-core profile P1 at a root v
# (cp = e = 0, n222 = 6, (4,4,4)x18, (3,3,3)x222, E24 = 24, E34 = 12, E33 = 327).
# Variables: n_T (20 triples), a_Q (V2 on pair Q), b_Q (V4 with support Q^c), and edge-class counts
#   g_T = e(T, T^c) (stored once per complementary pair), h_{T,Q} = e(T-class, V4_Q) for Q in T, c_Q = e(V2_Q, V4_Q).
# Constraints (all proved local facts at v):
#   coverage: for each branch i, (# N4 vertices whose support contains i) = 125 (cp = e = 0: each N3 vertex has 5 N4-children);
#   degrees: 3 n_T = g + sum_Q h_{T,Q};  2 b_Q = c_Q + sum_T h_{T,Q};  4 a_Q = c_Q;
#   class totals E33, E34, E24;
#   C4-free: c_Q <= 2 b_Q and e <= Zarankiewicz-type caps (KST cherry bounds), g_T <= KST(n_T, n_{T^c}).
import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
B=range(6); T=list(itertools.combinations(B,3)); Q=list(itertools.combinations(B,2))
comp=lambda t: tuple(sorted(set(B)-set(t)))
TP=[t for t in T if t<comp(t)]   # 10 complementary pairs
var={}
def V(name):
    if name not in var: var[name]=len(var)
    return var[name]
for t in T: V(('n',t))
for q in Q: V(('a',q)); V(('b',q)); V(('c',q))
for t in TP: V(('g',t))
for t in T:
    for q in Q:
        if set(q)<=set(t): V(('h',t,q))
rows=[]; lo=[]; hi=[]
def add(coefs,l,h):
    r=np.zeros(len(var))
    for k,c in coefs: r[var[k]]+=c
    rows.append(r); lo.append(l); hi.append(h)
add([(('n',t),1) for t in T],222,222); add([(('a',q),1) for q in Q],6,6); add([(('b',q),1) for q in Q],18,18)
for i in B:
    add([(('n',t),1) for t in T if i in t]+[(('a',q),1) for q in Q if i in q]+[(('b',q),1) for q in Q if i not in q],125,125)
for t in T:
    g=('g',t) if t in TP else ('g',comp(t))
    add([(('n',t),3),(g,-1)]+[(('h',t,q),-1) for q in Q if set(q)<=set(t)],0,0)
for q in Q:
    add([(('b',q),2),(('c',q),-1)]+[(('h',t,q),-1) for t in T if set(q)<=set(t)],0,0)
    add([(('a',q),4),(('c',q),-1)],0,0)
add([(('g',t),1) for t in TP],327,327); add([(k,1) for k in var if k[0]=='h'],12,12); add([(('c',q),1) for q in Q],24,24)
A=np.array(rows)
res=milp(np.zeros(len(var)),constraints=LinearConstraint(A,lo,hi),integrality=np.ones(len(var)),bounds=Bounds(0,np.inf),options={'time_limit':60})
print("status",res.status,res.message)
if res.x is not None:
    x=np.round(res.x).astype(int); inv={i:k for k,i in var.items()}
    print({inv[i]:x[i] for i in range(len(x)) if x[i]})
