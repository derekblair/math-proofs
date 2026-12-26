from pathlib import Path
from itertools import permutations
from collections import Counter
def span(bs):
 o=[0]
 for b in bs:o += [x^b for x in o]
 return o
def inds(m):return [i for i in range(32) if (m>>i)&1]
def solve(M):
 S=[set(inds(m)) for m in M];base=min(S[0]);b=[base]
 for x in sorted(S[0]):
  if x^base not in span([v^base for v in b[1:]]):b.append(x)
 assert len(b)==6
 vv=span([v^base for v in b[1:]])
 inv={v^base:i for i,v in enumerate(vv)}
 SS={inv[x] for x in S[0]}
 for j, T in enumerate(S):
  count=0;smallest=None
  def rec(dst,img):
   nonlocal count,smallest
   if len(dst)==6:
    count+=1
    A=[img[inv[x]]^dst[0] for x in range(32)]
    shift=img[inv[0]]^dst[0]
    M=[u^shift for u in A]
    assert len(set(M))==32 and set(A[x] for x in S[0])==T
    v=(shift,*M)
    if smallest is None or v<smallest:smallest=v
    return
   for t in sorted(T-set(dst)):
    z=t^dst[0]
    if z in img:continue
    more=img+[x^z for x in img]
    if any((more[i]^dst[0] in T)!=(i in SS) for i in range(len(img),len(more))):continue
    rec(dst+[t],more)
  for t in sorted(T):rec([t],[0])
  print(j,count,smallest)
import sys
f=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('row11-default.cfg')
m=[int(x,16) for x in f.read_text().splitlines()[0].split()]
print('from first target:'); solve(m)
print('from second target, staying in last three:'); solve(m[1:])
