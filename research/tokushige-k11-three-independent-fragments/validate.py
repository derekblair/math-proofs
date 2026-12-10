from pathlib import Path
import sys
base, raw, closure = map(Path,sys.argv[1:4])
r={q:int(w) for q,w in map(str.split,base.read_text().splitlines())}
b={q:int(w) for q,w in map(str.split,raw.read_text().splitlines())}
C={tuple(map(int,l.split(','))) for l in closure.read_text().splitlines()}
seen=set()
total=0
for wr,cr in zip(Path('WITNESS.tsv').read_text().splitlines(),Path('COVERAGE.tsv').read_text().splitlines(),strict=True):
 q,w,p=wr.split()
 k,n,N,old,F,count=cr.split()
 assert (q,w)==(k,n) and q not in seen and r[q]==b[q]==int(w)==int(N)-int(old)==int(F)
 A={tuple(map(int,t.split(','))) for t in p.split(';')}
 assert len(A)==int(count)==len(p.split(';'))
 v=list(map(int,q.split(',')))
 for P in A:
  assert len(P)==9
  x=v.copy(); extra=[]
  for k in range(0,9,3):
   i,j,t=P[k:k+3]
   assert 0<=i<len(x) and 0<=j<len(x) and i!=j and t>=1
   x[i]-=1; x[j]-=t;extra.append(1+t)
  assert min(x)>=0 and tuple(sorted(s for s in x+extra if s)) in C
 seen.add(q); total+=int(w)
print(len(seen),total,118030185-(sum(r.values())-total),sum(r.values())-total,sep='\t')
for q,w in r.items():
 if q not in seen: print(q,w,sep='\t',file=sys.stderr)
