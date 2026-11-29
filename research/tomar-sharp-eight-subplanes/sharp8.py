"""Check all subplanes by spanning from an ambient line and one off-line point."""
import json
from itertools import combinations
from pathlib import Path
L=[tuple(x)for x in json.loads(Path('sharp8.json').read_text())]
assert len(L)==len(set(L))==130
def mask(A):return sum(1<<i for i in A)
def pts(A):
 while A:
  b=A&-A;A^=b;yield b.bit_length()-1
J={}
for A in L:
 assert len(A)==len(set(A))==4
 assert all(0<=a<40 for a in A)
 n=mask(A)
 for a,b in combinations(sorted(A),2):
  assert (a,b)not in J;J[a,b]=n
assert len(J)==780
def join(a,b):return J[min(a,b),max(a,b)]
G=set()
for l in L:
 for a in range(40):
  if a in l:continue
  W=0
  for b in l:W|=join(a,b)
  assert W.bit_count()==13
  if all(join(u,v)&W==join(u,v)for u,v in combinations(pts(W),2)):G.add(W)
assert len(G)==8
assert all(sum(mask(l)&g==mask(l)for g in G)<=2 for l in L)
print('Sharp eight control: 130 ambient lines, 780 unique joins, 4680 spans, exactly 8 subplanes, max 2 per line.')
