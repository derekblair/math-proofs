#!/usr/bin/env python3
"""Necessary W7 paired-direction test on exact local correction keys."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
import os,sys

def diffs(X):
    return {a^b for a,b in combinations(X,2)}

def witness(X,need,k,N):
    need=frozenset(need)
    @lru_cache(None)
    def rec(X):
        missing=need-diffs(X)
        if not missing:return X
        gap=k-len(X)
        if gap<=0:return None
        xset=set(X)
        if gap==1:
            d=min(missing)
            for x in X:
                a=x^d
                if a not in xset:
                    Y=tuple(sorted((*X,a)))
                    if need<=diffs(Y):return Y
            return None
        d=min(missing)
        todo=set()
        for a in range(N):
            b=a^d
            if a>=b:continue
            added={a,b}-xset
            if 1<=len(added)<=gap:todo.add(tuple(sorted(added)))
        for V in sorted(todo,key=lambda v:(len(v),v)):
            Y=rec(tuple(sorted((*X,*V))))
            if Y is not None:return Y
        return None
    return rec(tuple(sorted(X)))

if __name__=="__main__":
    bank=Path(sys.argv[1]);E=list(map(int,sys.argv[2:]))
    A=[0,1,2,4,8,16,32,64,*E]
    assert len(set(A))==len(A)==12
    required=[]
    for d in range(1,128):
        c=sum((a&d).bit_count()&1 for a in A)
        if min(c,12-c)==2:required.append(d)
    print("local two-point cut directions",required)
    keep=[]
    counter=Counter()
    for line in bank.read_text().splitlines():
        X=tuple(map(int,line.split()))
        Y=witness(X,required,7,128)
        counter[Y is not None]+=1
        if Y is not None:
            assert set(X)<=set(Y) and len(Y)<=7 and set(required)<=diffs(Y)
            keep.append(line)
    print("rejected",counter[False],"retained",counter[True])
    if os.environ.get("R7_RETAINED"):
        Path(os.environ["R7_RETAINED"]).write_text("".join(x+"\n" for x in keep))
