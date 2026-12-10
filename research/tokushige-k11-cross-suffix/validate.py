from pathlib import Path
from fractions import Fraction
import sys
b,res,split,pol,tri,first,mixed,sg,third,opp=map(Path,sys.argv[1:])
R={q:int(w) for q,w in map(str.split,res.read_text().splitlines())}
seen={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
for p,f in ((pol,'ONE-POSITIVE.tsv'),(pol,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(first,'FIRST-TWO-COLD.log'),(mixed,'TWO-COLD.log'),(mixed,'SIGNED-COLD.log'),(sg,'COLD.log'),(third,'THIRD-TWO-COLD.log')):
 seen.update(l.split()[0] for l in (p/f).read_text().splitlines())
prev={a[0]:int(a[7]) for a in map(str.split,(opp/'OPPOSITE-EXACT-SCOPE.log').read_text().splitlines())}
tot=0;n=0
for a,b in zip((b/'CROSS-SCOPE.log').read_text().splitlines(),(b/'CROSS-COLD.log').read_text().splitlines(),strict=True):
 q,w,t,k,N,A,L,F,old=a.split()
 sq,sw,st,M,B,sk=b.split()
 assert [q,w,t,k]==[sq,sw,st,sk] and int(k)==5 and int(5*Fraction(int(B),int(M)))+1==int(k)
 assert q not in seen and R[q]==int(w)==int(F)==int(L)==int(N)-int(old) and N==A
 old=prev.get(q,0)
 extra=int(w)-old;assert extra>0
 print(q,w,old,extra,sep='\t');tot+=extra;n+=1;seen.add(q)
assert n==3 and tot==14148
print('additional',tot,'coverage lower',115844076+tot,'uncertified upper',118030185-(115844076+tot))
