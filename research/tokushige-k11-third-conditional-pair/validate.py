from pathlib import Path
from fractions import Fraction
import sys
b,res,split,old,tri,p,m,s=map(Path,sys.argv[1:])
r={q:int(w) for q,w in map(str.split,res.read_text().splitlines())}
used={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
for d,f in ((old,'ONE-POSITIVE.tsv'),(old,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(p,'FIRST-TWO-COLD.log'),(m,'TWO-COLD.log'),(m,'SIGNED-COLD.log'),(s,'COLD.log')):
  used.update(l.split()[0] for l in (d/f).read_text().splitlines())
i=[l.split() for l in (b/'THIRD-TWO-INDEP.log').read_text().splitlines()[:-1]]
a=[l.split() for l in (b/'THIRD-TWO-SCOPE.log').read_text().splitlines()]
c=[l.split() for l in (b/'THIRD-TWO-COLD.log').read_text().splitlines()]
n=0;p=0
assert len(i)==len(a)==len(c)==15
for (_,q,sel,k,N,A,_,_),z,(sq,w,ss,M,B,sk) in zip(i,a,c):
  assert [q,sel,k]==[sq,ss,sk] and [q,w,sel,k,N,A]==z[:6]
  assert r[q]==int(w) and q not in used and 0<=int(B)<int(M) and int(9*Fraction(int(B),int(M)))+1==int(k)
  A,N,R=map(int,(A,N,w));assert R<=N and A<=N
  l=max(0,A+R-N);assert l==int(z[6]);n+=l;p+=l>0;used.add(q)
  print(q,N,R,A,l,sep='\t')
assert n==86058 and p==13
print('new guaranteed',n,'coverage lower',115710750+n,'uncertified upper',118030185-(115710750+n))
