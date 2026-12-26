# [HP] Carrier systems for generalised reflection lifts. Labels 0 (centre) and 1..4 (direction pairs) on points of F3^K.
# Rule: on every line {z1,z2,z3} of F3^K (distinct, z1+z2+z3=0) with all three labelled, the label multiset must be
# {0,i,i} or {i,j,k} (i,j,k distinct nonzero). Then L = U_f X_f x S_f is a cap whenever S = symmetric source cap.
# Lift size = sum_f |X_f| * |S_f| (S_0 = C, S_i = A_i).  Usage: carriers_sat.py K M0 M1 [timeout]
import sys, itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
K=int(sys.argv[1]); M0=int(sys.argv[2]); M1=int(sys.argv[3]); solver=sys.argv[4] if len(sys.argv)>4 else 'cadical195'
pts=list(itertools.product(range(3),repeat=K)); idx={p:i for i,p in enumerate(pts)}
pool=IDPool(); X=lambda p,f: pool.id(('x',p,f))
cnf=CNF()
for p in range(len(pts)):
    for f,g in itertools.combinations(range(5),2): cnf.append([-X(p,f),-X(p,g)])
def allowed(t):
    s=sorted(t)
    if s[0]==0: return s[1]==s[2] and s[1]!=0
    return len(set(s))==3
lines=set()
for a in range(len(pts)):
    for b in range(a+1,len(pts)):
        c=idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(K))]
        if c>b: lines.add((a,b,c))
forb=[t for t in itertools.product(range(5),repeat=3) if not allowed(t)]
for (a,b,c) in lines:
    for (f,g,h) in forb: cnf.append([-X(a,f),-X(b,g),-X(c,h)])
for f in range(5):
    need=M0 if f==0 else M1
    if need>0:
        enc=CardEnc.atleast([X(p,f) for p in range(len(pts))],bound=need,vpool=pool,encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
# symmetry breaking: translation invariance is NOT a symmetry (0 is special? no: lines are translation invariant) -> fix point 0 to label 0 if M0>0
if M0>0: cnf.append([X(0,0)])
t=time.time()
with Solver(name=solver,bootstrap_with=cnf.clauses) as s:
    r=s.solve(); print(f'K={K} M0={M0} M1={M1} lines={len(lines)} sat={r} {time.time()-t:.1f}s',flush=True)
    if r:
        mod=set(v for v in s.get_model() if v>0)
        lab={f:[pts[p] for p in range(len(pts)) if X(p,f) in mod] for f in range(5)}
        print({f:len(v) for f,v in lab.items()}); print(lab)
