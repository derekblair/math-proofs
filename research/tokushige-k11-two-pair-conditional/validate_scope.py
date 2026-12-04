from pathlib import Path
import sys
b=Path(sys.argv[1]); res,split,old,tri=map(Path,sys.argv[2:])
counts={q:int(w) for q,w in map(str.split,res.read_text().splitlines())}
used={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
for d,f in ((old,'ONE-POSITIVE.tsv'),(old,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv')):
  for l in (d/f).read_text().splitlines():
    q,w,*_=l.split()
    assert q not in used and counts[q]==int(w)
    used.add(q)
assert len(used)==160 and sum(counts[q] for q in used)+2729205==sum(counts.values())
accept={(q,sel,int(k)):(int(n),int(a)) for q,sel,k,n,a in map(str.split,(b/'independent-results.tsv').read_text().splitlines()[1:])}
total=0;seen=set()
for q,w,sel,mass,bound,limit in map(str.split,(b/'FIRST-TWO-COLD.log').read_text().splitlines()):
  R,M,B,k=map(int,(w,mass,bound,limit))
  assert q not in used and q not in seen and counts[q]==R and 0<=B<M and (k-1)*M<=9*B<k*M
  N,A=accept[q,sel,k]
  assert 0<=A<=N and 0<=R<=N
  lower=max(0,R+A-N);total+=lower;seen.add(q)
  print(q,N,R,A,lower,sep='\t')
assert total==151038 and len(seen)==6
print('Coverage lower bound:',115300980+total,'of',118030185)
print('Uncertified upper bound:',118030185-(115300980+total))
