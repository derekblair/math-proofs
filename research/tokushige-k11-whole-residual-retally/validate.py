from pathlib import Path
import sys
prev, raw, cl, orth = map(Path,sys.argv[1:5])
r={q:int(w) for q,w in map(str.split,prev.read_text().splitlines())}
b={q:int(w) for q,w in map(str.split,raw.read_text().splitlines())}
C={tuple(map(int,l.split(','))) for l in cl.read_text().splitlines()}
Porth={a[0]:int(a[4]) for a in map(str.split,orth.read_text().splitlines())}
def witness(q,p,mode,n):
 v=list(map(int,q.split(',')))
 A={tuple(map(int,t.split(','))) for t in p.split(';')}
 assert len(A)==n==len(p.split(';'))
 d=3 if mode=='111' else 4
 for P in A:
  assert len(P)==3*d
  x=v.copy(); extra=[]; z=[]
  for k in range(0,3*d,d):
   if d==3:
    i,j,t=P[k:k+d];u=1
   else:
    i,j,u,t=P[k:k+d]
   assert 0<=i<len(x) and 0<=j<len(x) and i!=j and 1<=u<=t
   x[i]-=u; x[j]-=t;extra.append(u+t);z.append(u)
  assert sorted(z)==([1,1,1] if d==3 else [1,1,2])
  assert min(x)>=0 and tuple(sorted(s for s in x+extra if s)) in C
seen=set()
total=0
for mode in ('111','211'):
 n=inc=0
 for wr,cr in zip(Path(mode+'.tsv').read_text().splitlines(),Path(mode+'.log').read_text().splitlines(),strict=True):
  q,w,p=wr.split();k,m,N,O,F,count=cr.split()
  assert (q,w)==(k,m) and q not in seen and b[q]==int(w)==int(N)-int(O)==int(F)
  witness(q,p,mode,int(count));seen.add(q)
  n+=1;inc+=r[q];r[q]=0
 print(mode,n,inc,sep='\t');total+=inc
q,w,p=Path('HARD.tsv').read_text().split()
k,m,N,O,old,F,new,overlap,miss,count=Path('HARD.log').read_text().split()
assert (q,w)==(k,m) and q not in seen and int(w)==b[q]==int(N)-int(O)
assert int(old)==Porth[q] and b[q]-int(old)==r[q]
assert int(F)==int(old)+int(new)==int(w)-int(miss) and 0<=int(overlap)<=int(old)
witness(q,p,'111',int(count))
r[q]-=int(new);total+=int(new)
print('hard',int(new),'remaining',r[q],sep='\t')
print('total',total,'certified',118030185-sum(r.values()),'remaining',sum(r.values()),sep='\t')
for q,w in r.items():
 if w:print(q,w,sep='\t',file=sys.stderr)
