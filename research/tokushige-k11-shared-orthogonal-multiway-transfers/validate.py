from pathlib import Path
from itertools import permutations, combinations
import sys,re
b,inp,cl,rr,sp,pol,tri,first,mix,sg,third,opp,cross,frag=map(Path,sys.argv[1:])
R={q:int(w) for q,w in map(str.split,rr.read_text().splitlines())}
C={tuple(map(int,l.split(','))) for l in cl.read_text().splitlines()}
legacy={l.split()[1] for l in sp.read_text().splitlines() if l.split()[0] in ('one','23')}
for d,f in ((pol,'ONE-POSITIVE.tsv'),(pol,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(first,'FIRST-TWO-COLD.log'),(mix,'TWO-COLD.log'),(mix,'SIGNED-COLD.log'),(sg,'COLD.log'),(third,'THIRD-TWO-COLD.log'),(opp,'OPPOSITE-COLD.log'),(cross,'CROSS-COLD.log')):
 legacy.update(l.split()[0] for l in (d/f).read_text().splitlines())
prior={a[0]:list(map(int,a[1:])) for a in map(str.split,(frag/'COVERAGE.tsv').read_text().splitlines())}
assert len(prior)==479 and sum(a[3] for a in prior.values())==1630701
def plans(txt):
 return [tuple(map(int,s.split(','))) for s in txt.split(';')]
def valid(q,x,m):
 if m=='multi':
  i,j,k,a,b=x
  assert len({i,j,k})==3 and min(i,j,k)>=0 and max(i,j,k)<len(q) and a in (1,2) and b>0
  t=q.copy();t[i]-=a;t[j]-=1;t[k]-=b;t.append(a+1+b)
 else:
  i,j,a,k,l,b=x;u=2 if m=='orth' else 1
  assert i!=j and k!=l and min(i,j,k,l)>=0 and max(i,j,k,l)<len(q) and a>=u and b>0
  assert m=='orth' or len({i,j,k,l})<4
  t=q.copy();t[i]-=u;t[j]-=a;t[k]-=1;t[l]-=b;t.extend((u+a,1+b))
 return min(t)>=0 and tuple(sorted(z for z in t if z)) in C
def oldPlans(q):
 r=[(i,j,k) for i,j in permutations(range(len(q)),2) for k in range(1,q[j]+1)]
 out=set()
 for (i,j,a),(k,l,b) in combinations(r,2):
  if len({i,j,k,l})!=4 or q[i]==q[k]==1 and a==q[j] and b==q[l]:continue
  t=q.copy();t[i]-=1;t[j]-=a;t[k]-=1;t[l]-=b;t.extend((1+a,1+b))
  if tuple(sorted(z for z in t if z)) in C:out.add((i,j,a,k,l,b))
 return out
seen=set();counts={}
for m in ('shared','resweep','orth','multi'):
 total=0;ln=0;positive=0
 for il,o in zip((inp/(m+'.tsv')).read_text().splitlines(),(b/(m+'.log')).read_text().splitlines(),strict=True):
  row=il.split();a=o.split()
  q,w=row[:2];w=int(w)
  assert q not in legacy and q not in seen and R[q]==w and a[0]==q and int(a[1])==w and int(a[2])-int(a[3])==w
  seq=list(map(int,q.split(',')))
  each=plans(row[-1]);assert each and len(each)==len(set(each)) and all(valid(seq,p,m) for p in each)
  if m=='resweep':
   F=int(row[2]);assert q in prior and prior[q][:4]==list(map(int,a[1:5])) and F==prior[q][3]
   assert len(plans(row[3]))==prior[q][4] and set(plans(row[3]))==oldPlans(seq)
   extra=int(a[5]);assert F+extra<=w and len(each)==int(a[6])
  else:
   assert q not in prior
   extra=int(a[4]);assert extra<=w and len(each)==int(a[5])
  assert extra>=0
  seen.add(q);total+=extra;ln+=1;positive+=extra>0
 counts[m]=total
 print(m,ln,positive,total,sep='\t')
assert counts==dict(shared=76608,resweep=3672,orth=91755,multi=44460)
n=sum(counts.values())
print('new',n,'coverage lower',117488925+n,'uncertified upper',118030185-(117488925+n))
