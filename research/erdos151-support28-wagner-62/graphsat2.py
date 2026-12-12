from collections import Counter,defaultdict
from itertools import combinations, permutations,product
from pathlib import Path
import json,os,re,sys,time,hashlib
from z3wrap import Z
def bit(a,x):return (a>>x)&1
def neg(a):
 if a=='true':return 'false'
 if a=='false':return 'true'
 return '(not '+a+')'
def and_(a):
 a=[x for x in a if x!='true']
 return 'false' if 'false' in a else 'true' if not a else a[0] if len(a)==1 else '(and '+' '.join(a)+')'
def or_(a):
 a=[x for x in a if x!='false']
 return 'true' if 'true' in a else 'false' if not a else a[0] if len(a)==1 else '(or '+' '.join(a)+')'
def count(a,k):
 k-=sum(x=='true' for x in a);a=[x for x in a if x not in ('true','false')]
 return 'false' if not 0<=k<=len(a) else 'true' if not a else '((_ pbeq '+str(k)+' '+' '.join(['1']*len(a))+') '+' '.join(a)+')'
def name(i,j):return 'e'+str(min(i,j))+'_'+str(max(i,j))
def build(S,C,full=False):
 A,H,L=map(S.__getitem__,('A','H','L'))
 N=28
 def e(i,j):
  if i==j:return 'false'
  if i>j:i,j=j,i
  if i>=4:return name(i,j)
  return ('true' if (bit(A[i],j) if j<4 else bit(C[j-4],i)) else 'false')
 lines=[]
 def assertion(a):
  if a!='true':lines.append('(assert '+a+')')
 for i,j in combinations(range(4,N),2):lines.append('(declare-const '+name(i,j)+' Bool)')
 for i in range(N):
  assertion(count([e(i,j) for j in range(N) if j!=i],(9+(i>=2)) if i<4 else 8))
 for i,j in combinations(range(N),2):
  v=e(i,j)
  if v=='false':continue
  cd=(4 if bit(H[i],j) else 2 if bit(L[i],j) else 3) if i<4 and j<4 else 3
  nn=[and_([e(i,k),e(j,k)]) for k in range(N) if k not in (i,j)]
  assertion(or_([neg(v),count(nn,cd)]))
 for U in combinations(range(N),4):
  assertion(neg(and_([e(i,j) for i,j in combinations(U,2)])))
 # Canonical adjacency rows in every fixed visibility class.
 for m in sorted(set(C)):
  U=[i+4 for i,v in enumerate(C) if v==m]
  for i,j in zip(U,U[1:]):
   ans='true'
   for k in reversed(range(4,N)):
    if k in (i,j):continue
    a,b=e(i,k),e(j,k)
    ans=or_([and_([neg(a),b]),and_(['(= '+a+' '+b+')',ans])])
   assertion(ans)
 # Exact exception links up to each signed fixed exceptional marking.
 chart_counts=[]
 for v,T in enumerate(S['type']):
  E=[i for i in range(4) if e(i,v)=='true']
  B=[i for i in range(4,N) if e(i,v)=='true']
  groups=defaultdict(list)
  for i in B:groups[C[i-4]&A[v]].append(i)
  r=set()
  for W in T:
   D=[x.bit_count() for x in W]
   for J in permutations(range(len(W)),len(E)):
    if any(D[t]!=(4 if bit(H[v],i) else 2 if bit(L[v],i) else 3) for i,t in zip(E,J)):continue
    if any(bit(W[J[i]],J[j])!=bit(A[E[i]],E[j]) for i,j in combinations(range(len(E)),2)):continue
    G=defaultdict(list)
    for i,d in enumerate(D):
     if i in J:continue
     if d!=3:raise ValueError('not all ordinary mid')
     G[sum(1<<q for q,t in zip(E,J) if bit(W[i],t))].append(i)
    if any(len(G[m])!=len(groups[m]) for m in set(groups)|set(G)):continue
    for P in product(*(permutations(groups[m]) for m in G)):
     M={t:q for m,Pm in zip(G,P) for t,q in zip(G[m],Pm)}
     r.add(tuple(sorted(name(M[i],M[j]) for i,j in combinations(sorted(M),2) if bit(W[i],j))))
  chart_counts.append(len(r))
  all_pairs=sorted(name(i,j) for i,j in combinations(B,2));Lsig=[]
  for F in sorted(r):
   F=set(F);Lsig.append(and_([x if x in F else neg(x) for x in all_pairs]))
  if os.getenv('SELECT')=='1':
   names=[f'sel_{v}_{j}' for j in range(len(Lsig))]
   for n,t in zip(names,Lsig):
    lines.append('(declare-const '+n+' Bool)')
    assertion(or_([neg(n),t]))
   assertion(or_(names))
  else:assertion(or_(Lsig))
 if os.getenv('LOCAL')=='1':
  for x in range(4,N):
   for i in range(4):
    if e(x,i)!='true':continue
    for j in range(4,N):
     if x==j or e(i,j)!='false':continue
     need=[and_([e(i,k),e(j,k),e(x,k)]) for k in range(N) if k not in (i,j,x)]
     assertion(or_([neg(e(x,j)),or_(need)]))
 if full:
  for x in range(4,N):
   U=[i for i in range(N) if e(x,i)!='false']
   for Q in combinations(U,4):
    assertion(or_([neg(e(x,i)) for i in Q]+[e(i,j) for i,j in combinations(Q,2)]))
 return lines,e,chart_counts
def parse(model):
 return {x:b=='true' for x,b in re.findall(r'(e\d+_\d+) -> (true|false)',model)}
def alpha(e,x):
 U=[i for i in range(28) if e(x,i)]
 return [q for q in combinations(U,4) if not any(e(i,j) for i,j in combinations(q,2))]
def run(S,C,ms,job):
 t=time.monotonic();lines,e,chars=build(S,C,os.getenv('FULL')=='1')
 formula='\n'.join(lines)
 print(job,'formula sha256',hashlib.sha256(formula.encode()).hexdigest(),flush=True)
 if os.getenv('FORMULA_ONLY')=='1':return
 Z0=Z(ms);Z0.load(formula)
 print(job,'loaded',len(lines),'chart roots',chars,'seconds',round(time.monotonic()-t,2),flush=True)
 for k in range(400):
  a,s=Z0.solve()
  if a!=1:
   print(job,'UNSAT' if a<0 else 'UNKNOWN',s,'round',k,'seconds',round(time.monotonic()-t,2),flush=True)
   return
  M=parse(s)
  assert len(M)==276,len(M)
  E=lambda i,j:(False if e(i,j)=='false' else True if e(i,j)=='true' else M[e(i,j)])
  assert all(sum(E(i,j) for j in range(28))==(9+(i>=2) if i<4 else 8) for i in range(28))
  assert all(not E(i,j) or sum(E(i,k)&E(j,k) for k in range(28))==(4 if i<4 and j<4 and bit(S['H'][i],j) else 2 if i<4 and j<4 and bit(S['L'][i],j) else 3) for i,j in combinations(range(28),2))
  assert not any(all(E(i,j) for i,j in combinations(U,2)) for U in combinations(range(28),4))
  bad=[(x,Q) for x in range(4,28) for Q in alpha(E,x)]
  if not bad:
   p=Path('positive-'+str(job)+'.json');p.write_text(json.dumps([[int(E(i,j)) for j in range(28)] for i in range(28)]))
   print(job,'VALID TYPED POSITIVE',p,flush=True);return
  Z0.load('\n'.join('(assert '+or_([neg(e(x,i)) for i in Q]+[e(i,j) for i,j in combinations(Q,2)])+')' for x,Q in bad))
 print(job,'ITERATION CAP',flush=True)
if __name__=='__main__':
 f=sys.argv[1];S=json.loads(next(x.removeprefix('SEED ') for x in Path(f).read_text().splitlines() if x.startswith('SEED ')))
 D=json.loads(Path(Path(f).stem+'.ledger.json').read_text())['remaining']
 i=int(sys.argv[2]);run(S,D[i],int(sys.argv[3]),i)
