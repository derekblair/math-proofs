from pathlib import Path
from fractions import Fraction
import sys
b,rem,sp,pol,tri,first,mixed,signed,third=map(Path,sys.argv[1:])
res={q:int(w) for q,w in map(str.split,rem.read_text().splitlines())}
fixed={l.split()[1] for l in sp.read_text().splitlines() if l.split()[0] in ('one','23')}
for path,f in ((pol,'ONE-POSITIVE.tsv'),(pol,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(mixed,'SIGNED-COLD.log'),(signed,'COLD.log')):
  fixed.update(l.split()[0] for l in (path/f).read_text().splitlines() if l and l[0].isdigit())
oldtwo={}
for path,f in ((first,'FIRST-TWO-SCOPE.log'),(mixed,'TWO-SCOPE.log'),(third,'THIRD-TWO-SCOPE.log')):
  for l in (path/f).read_text().splitlines():
    q,w,t,k,N,A,L,*_=l.split()
    assert q not in oldtwo
    oldtwo[q]=[w,t,k,N,A,L]
two=0; nt=0
for l in (b/'TWO-EXACT-SCOPE.log').read_text().splitlines():
  q,w,t,k,N,A,L,F,d,old,*_=l.split()
  assert oldtwo.pop(q)==[w,t,k,N,A,L] and res[q]==int(w) and int(N)-int(old)==int(w)
  assert int(F)-int(L)==int(d)>=0 and (q not in fixed or int(d)==0)
  if int(d):print('two',q,L,F,d,sep='\t')
  two+=int(d);nt+=1;fixed.add(q)
assert not oldtwo and nt==33 and two==12312
opp=0; no=0
for l,s in zip((b/'OPPOSITE-EXACT-SCOPE.log').read_text().splitlines(),(b/'OPPOSITE-COLD.log').read_text().splitlines(),strict=True):
  q,w,t,k,N,A,L,F,old,_=l.split()
  sq,sw,st,M,B,sk=s.split()
  assert [q,w,t,k]==[sq,sw,st,sk] and 1+int(3*Fraction(int(B),int(M)))==int(k)
  assert q not in fixed and int(w)==res[q] and int(N)-int(old)==int(w) and int(F)>=int(L)
  fixed.add(q);opp+=int(F);no+=1
  print('opp',q,L,F,sep='\t')
assert no==6 and opp==34956
coverage=115796808+opp+two
print('improvement',opp+two,'coverage lower',coverage,'uncertified upper',118030185-coverage)
