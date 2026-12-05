#!/usr/bin/env python3
"""Independent exhaustive clipped-cut/demand table audit."""
import sys
P={(i,j) for i in range(5) for j in range(5) if abs(i-j)<=1}
codes=[[]]+[[p] for p in sorted(P)]+[[(i,i+1),(i+1,i)] for i in range(4)]
def lows(i):
    return [(4-a,4-b) for a,b in codes[i]]
def fits(state, demands):
    r,s=state
    return any(r>=a and s>=b for a,b in demands)
def admissible_exist(state, uppers):
    r,s=state
    return any(r<=t and s<=u for t,u in uppers)
def fork(r,s,t,u):
    a,b=r+t,s+u
    return min(4,a,1+b),min(4,b,1+a)
def replay(source):
    n=0
    for row in source:
        i,j,p,c,v=map(int,row.split())
        assert (i,j)==divmod(n,18)
        a,b=lows(i),lows(j)
        for r,s in P:
            inverse=any(admissible_exist((t,u),codes[j]) and fits(fork(r,s,t,u),a)
                        for t,u in P)
            assert inverse==fits((r,s),lows(p)),(i,j,r,s,p)
            assert (fits((r,s),a) and fits((r,s),b))==fits((r,s),lows(c)),(i,j,r,s,c)
        assert v==any(admissible_exist((r,s),codes[i]) and fits((r,s),b) for r,s in P)
        n+=1
    assert n==324
    print('PASS 324 cut/demand lattice rows and all 13 possible real cuts')
if __name__=='__main__':
    replay(sys.stdin)
