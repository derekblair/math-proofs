from itertools import permutations
from collections import Counter,defaultdict
def edge(u,v):return min(u,v),max(u,v)
def D(C):
 R=set()
 for u,v in C:
  i=(u^v).bit_length()-1
  R^={(u&~(1<<i|1<<j),min(i,j),max(i,j)) for j in range(7) if j!=i}
 return R
def readP():
 P=[]
 for l in open('markers.in'):
  xs=list(map(int,l.split()));m=xs[5];L=tuple(xs[6:6+m]);h=xs[6+m];H=tuple(xs[7+m:])
  assert len(H)==h
  P.append((L,H))
 return P
