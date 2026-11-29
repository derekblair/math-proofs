"""Compare the exhaustive independently enumerated catalogue outputs."""
from pathlib import Path
from witness import check_file
from isomorphism import run as classify_substrates
EXPECTED={'040-3-4':(6,6),'041-3-4':(6,6),'266-3-0':(6,12),'294-3-4':(12,12),'295-3-4':(6,6)}
def totals(p):
 L=p.read_text().splitlines()
 assert L and L[-1].startswith('TOTAL ') and sum(x.startswith('TOTAL ')for x in L)==1
 assert not any(x.startswith('CAPPED')for x in L)
 return tuple(map(int,L[-1].split()[1:])), [tuple(map(int,x.split()[1:]))for x in L if x.startswith('PROFILE ')]
names={p.name for p in Path('inputs').glob('*.TD')}
assert len(names)==7420
for d in ('outputs','exact2'):
 assert {p.name.removesuffix('.log') for p in Path(d).glob('*.log')}==names
pairs={}
covernodes=alignments=0
for p in sorted(names):
 chart=p.removesuffix('.TD')
 (n,c,t,tc,w),_=totals(Path('outputs')/(p+'.log'))
 (a,b,q,k,s),profiles=totals(Path('exact2')/(p+'.log'))
 alignments+=k;covernodes+=s
 assert t==tc and b==q==0
 assert (t,a)==EXPECTED.get(chart,(0,0))
 assert profiles==([(9,9,a)] if a else [])
 if t:pairs[chart]=(t,a)
assert pairs==EXPECTED
assert (alignments,covernodes)==(40474,12090329)
print(f"Independent integrity: {alignments} retained-line alignments; {covernodes} exact-cover nodes.")
for chart,(t,a) in pairs.items():
 p=Path('quads')/(chart+'.TD.log')
 (n,c,x,xc,w,q),profiles=totals(p)
 assert (x,xc,q)==(t,t,0) and profiles==[(9,9,t)]
 Z=check_file(p)
 assert Z
 print(chart,'chart-pair hits',t,'aligned hits',a,'raw valid controls',len(Z))
assert classify_substrates(sorted(pairs))==7
print('PASS: both 7420-chart searches; zero nonconcurrent triples, mixed triples, or relaxed quartets.')
