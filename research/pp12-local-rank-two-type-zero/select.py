#!/usr/bin/env python3
import sys
N=11679
def select(path, indices):
    L=open(path).read().splitlines()
    assert len(L)==N
    for i in indices:print(i,L[i])
if __name__=='__main__':
    if sys.argv[2]=='pilot':
        # One deterministic midpoint in each consecutive equal-width bucket.
        D=160
        select(sys.argv[1], [((2*i+1)*N)//(2*D) for i in range(D)])
    else:
        a,b=map(int,sys.argv[2:4])
        assert 0<=a<b<=N
        select(sys.argv[1],range(a,b))
