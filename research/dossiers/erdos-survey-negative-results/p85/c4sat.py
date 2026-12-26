#!/usr/bin/env python3
"""[HP] Exact SAT: does a C4-free graph on n vertices with min degree >= d exist?
mode 'generic': no structure (optionally require vertex 0 degree >= d+1).
mode 'struct' : n = d^2, d odd; uses the structure lemma (see LEMMA.md).
Writes model (edge list) if SAT.  usage: c4sat.py mode d n [solver] [timeout_s] [symbreak]"""
import sys, itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
mode=sys.argv[1]; d=int(sys.argv[2]); n=int(sys.argv[3])
sname=sys.argv[4] if len(sys.argv)>4 else 'cadical153'
sb=int(sys.argv[6]) if len(sys.argv)>6 else 0
pool=IDPool(); cnf=CNF()
fixed={}  # pair -> True/False
def P(a,b): return (a,b) if a<b else (b,a)
if mode=='struct':
  assert n==d*d and d%2==1
  N=list(range(1,d+2)); blocks={}
  nxt=d+2
  for u in N:
    blocks[u]=list(range(nxt,nxt+d-2)); nxt+=d-2
  assert nxt==n
  partner={u:(u+1 if u%2==1 else u-1) for u in N}
  bl={}
  for u in N:
    for w in blocks[u]: bl[w]=u
  for a,b in itertools.combinations(range(n),2):
    if a==0: fixed[(a,b)]= b in N
    elif a in N and b in N: fixed[(a,b)]= partner[a]==b
    elif a in N: fixed[(a,b)]= bl[b]==a
    else:
      if partner[bl[a]]==bl[b]: fixed[(a,b)]=False   # lemma: partner blocks anticomplete (also implied by C4 clauses)
elif mode=='generic':
  pass
def E(a,b):
  p=P(a,b)
  if p in fixed: return fixed[p]
  return pool.id(('e',)+p)
def lit_true(x): return x is True
# C4-free: for each pair x<y, at most one common neighbour
nclauses=0
for x,y in itertools.combinations(range(n),2):
  cs=[]; forced=0
  for z in range(n):
    if z==x or z==y: continue
    a,b=E(x,z),E(y,z)
    if a is False or b is False: continue
    if a is True and b is True: forced+=1; continue
    c=pool.id(('c',x,y,z))
    cl=[-l for l in (a,b) if l is not True]+[c]
    cnf.append(cl); cs.append(c)
  if forced>=2: print('fixed part already has C4',x,y); sys.exit(1)
  if forced==1:
    for c in cs: cnf.append([-c])
  elif len(cs)>1:
    enc=CardEnc.atmost(lits=cs,bound=1,vpool=pool,encoding=EncType.seqcounter); cnf.extend(enc.clauses)
# degree constraints
for x in range(n):
  lits=[]; base=0
  for z in range(n):
    if z==x: continue
    e=E(x,z)
    if e is True: base+=1
    elif e is False: continue
    else: lits.append(e)
  need=d-base
  if mode=='generic' and x==0 and sb: need=d+1-base
  if need>len(lits): print('UNSAT trivially at',x); print('RESULT UNSAT'); sys.exit(0)
  if need>0:
    enc=CardEnc.atleast(lits=lits,bound=need,vpool=pool,encoding=EncType.seqcounter); cnf.extend(enc.clauses)
  # max degree d+1 (lemma: Delta<=d+1); valid in both modes for n=d^2 only -- only add in struct mode
  if mode=='struct' and lits:
    enc=CardEnc.atmost(lits=lits,bound=d+1-base,vpool=pool,encoding=EncType.seqcounter); cnf.extend(enc.clauses)
nv=len([k for k in pool.obj2id if k[0]=='e'])
print(f'mode={mode} d={d} n={n} edgevars={nv} vars={pool.top} clauses={len(cnf.clauses)}',flush=True)
t0=time.time()
with Solver(name=sname,bootstrap_with=cnf.clauses) as s:
  r=s.solve()
  print('RESULT','SAT' if r else 'UNSAT', f'{time.time()-t0:.1f}s',flush=True)
  if r:
    m=set(l for l in s.get_model() if l>0)
    edges=[p for p,v in fixed.items() if v]+[k[1:] for k,i in pool.obj2id.items() if k[0]=='e' and i in m]
    fn=f'model_{mode}_d{d}_n{n}.txt'
    open(fn,'w').write('\n'.join(f'{a} {b}' for a,b in sorted(edges))+'\n'); print('wrote',fn)
