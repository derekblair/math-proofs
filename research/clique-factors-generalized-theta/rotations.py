#!/usr/bin/env python3
"""Find all valid equal-size block cuts for a supplied fixed marking."""
from itertools import product
from random import Random
from euler_marking_replay import build, confirm_parts, gaps_ok

def allowed_rotations(n, r, ghost_gaps):
    """A gap j is just before the retained vertex of index j (indices cyclic).
    ghost_gaps is sorted in [0,n) and can contain repeated gap indices.
    """
    assert n > 0 and n % r == 0
    if len(ghost_gaps) < 2:
        return list(range(r))
    diff = [0]*(r+1)
    needed=0
    for a,b in zip(ghost_gaps,ghost_gaps[1:]+[ghost_gaps[0]+n]):
        if b-a>=r-1:
            continue
        needed+=1
        p,q=a%r,b%r
        if p<=q:
            diff[p]+=1;diff[q+1]-=1
        else:
            diff[p]+=1;diff[r]-=1
            diff[0]+=1;diff[q+1]-=1
    v=0; out=[]
    for i,z in enumerate(diff[:-1]):
        v+=z
        if v==needed:out.append(i)
    return out

def ghost_gaps_for(word, marks, kept):
    omit={m for i,m in enumerate(marks) if i not in kept}
    retained=0; gaps=[]
    for k in range(len(word)):
        if k in omit:gaps.append(retained)
        else:retained+=1
    return retained, sorted(g%retained for g in gaps)

def literal_rotations(n,r,gaps):
    out=[]
    for offset in range(r):
        loads=[0]*(n//r)
        for p in gaps:
            index=(p-offset)%n
            if index%r!=0:loads[index//r]+=1
        if max(loads,default=0)<=1:
            out.append(offset)
    return out

if __name__=="__main__":
    rng=Random(15567)
    for _ in range(30000):
        r,q=rng.randint(1,50),rng.randint(1,20)
        n=r*q
        gaps=sorted(rng.choices(range(n),k=rng.randrange(80)))
        assert allowed_rotations(n,r,gaps)==literal_rotations(n,r,gaps)
    word,marks=build([0,1,0,1],[1,2,2,2])
    yes=0
    for u,v in product([0,2],[1,3]):
        S={u,v}
        n,gaps=ghost_gaps_for(word,marks,S)
        assert n==9
        offsets=allowed_rotations(n,3,gaps)
        for a in offsets: confirm_parts(word,marks,S,[3]*3,a)
        yes += (not gaps_ok(word,marks,S,3) and bool(offsets))
    assert yes>0
    print(f"30000 repeated-gap rotation checks; {yes} marking(s) fail universal spacing but allow actual cuts")
