from pathlib import Path
import sys
old=Path(sys.argv[1])
r={q:int(w) for q,w in map(str.split,old.read_text().splitlines())}
seen=set()
for q,w,n in map(str.split,Path('SINGLETON-COLD.log').read_text().splitlines()):
 assert q not in seen and r[q]==int(w)==int(n)
 seen.add(q);r[q]=0
n1=6; inc1=369
a=set(Path('HARD-NEG.tsv').read_text().splitlines())|set(Path('OTHER-ROSTER.tsv').read_text().splitlines())
b=Path('TINY-COLD.tsv').read_text().splitlines()
assert len(a)==len(b)==54 and a==set(b)
for line in b:
 q,z=line.split()
 assert q not in seen and r[q]>0
 assert tuple(map(int,q.split(',')))==tuple(sorted(map(int,z.split(','))))
 r[q]-=1
rem={q:w for q,w in r.items() if w}
assert rem=={'2,4,4,4,4,4,4,4,4':9}
print('singletons',n1,inc1,'direct',len(b),'new',inc1+len(b),'certified',118030185-sum(rem.values()),'remaining',sum(rem.values()),sep='\t')
for q,w in rem.items():print(q,w,sep='\t',file=sys.stderr)
