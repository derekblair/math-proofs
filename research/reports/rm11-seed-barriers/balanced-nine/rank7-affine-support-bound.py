"""Safe Fourier-defect lower bound for spatial support weights 1 through 9."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
def span(points):
 s={0}
 for v in points:s|={x^v for x in s}
 return tuple(sorted(s))
@lru_cache(None)
def subspaces(d):
 if d==0:return ((0,),)
 return tuple(sorted(set(a for b in combinations(range(1,32),d) if len(a:=span(b))==1<<d)))
@lru_cache(None)
def exact_weights(w,r):
 # Normalize an affine basis of the spatial support and its signs.
 # Translation and affine phase modulation preserve Fourier weight.
 basis=[0,*[1<<i for i in range(r)]]
 extras=[x for x in range(1<<r) if x not in basis]
 out=set()
 for tail in combinations(extras,w-r-1):
  for neg in range(1<<len(tail)):
   t=0
   for u in range(1<<r):
    a=sum(1-2*((u&x).bit_count()&1) for x in basis)
    for j,x in enumerate(tail):a+=1-2*(((u&x).bit_count()^(neg>>j))&1)
    t+=bool(a%3)
   out.add(t)
 return tuple(sorted(out))
@lru_cache(None)
def bound(w,Q):
 if w==0:return 2*Q.bit_count()
 if w>9:return 0
 t=Q.bit_count();best=2*t+32
 for r in range(6):
  if not (r+1<=w<=1<<r):continue
  candidates=exact_weights(w,r)
  for D in subspaces(5-r):
   unused=set(range(32));pop=[]
   while unused:
    x=min(unused);cc={x^d for d in D};unused-=cc
    pop.append(sum((Q>>y)&1 for y in cc))
   pop.sort(reverse=True)
   for k in candidates:
    # A union of exactly k cosets, each of size |D|, has maximum
    # overlap with Q in the k cosets of largest occupancy.
    best=min(best,2*t+k*len(D)-3*sum(pop[:k]))
 return best
def scan(cfg,qs=range(6,22)):
 masks=[int(x,16) for x in cfg.read_text().splitlines()[0].split()]
 for q in qs:
  f=cfg.with_name(f'{cfg.stem}-q{q}.cases')
  for index,case in enumerate(f.read_text().splitlines()):
   t=list(map(int,case.split()));assert t[0]==q
   lows=[bound(w,Q) for w,Q in zip(t[1:5],masks)]
   if any(d<b for d,b in zip(t[5:],lows)):
    yield q,index,*lows
if __name__=='__main__':
 cfg=Path(sys.argv[1]);d=list(scan(cfg));print('blocked',len(d),flush=True)
 if len(sys.argv)>2:Path(sys.argv[2]).write_text(''.join(' '.join(map(str,t))+'\n' for t in d))
