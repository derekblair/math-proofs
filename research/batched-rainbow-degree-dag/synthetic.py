"""Build valid independent random presentations of the same circle 1-factorization."""
from random import Random
import sys
n,t=map(int,sys.argv[1:]);assert n%2==0
basis=[[(n-1,c),*(((c+i)%(n-1),(c-i)%(n-1))for i in range(1,n//2))] for c in range(n-1)]
rng=Random(230291+n)
for k in range(t):
 p=list(range(n));rng.shuffle(p)
 Q=[sorted(tuple(sorted((p[a],p[b])))for a,b in m)for m in basis]
 rng.shuffle(Q)
 print(k,0,*(a for M in Q for e in M for a in e))
