#!/usr/bin/env python3
"""Only retain an old replay when the old and corrected coverage are identical."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from collections import Counter
import os, subprocess, sys

def H(a):
    a=list(a)
    for d in (1,2,4,8,16,32,64):
        for i in range(128):
            if not i&d:
                a[i],a[i|d]=a[i]+a[i|d],a[i]-a[i|d]
    return a

def audit(row):
    n=list(map(int,row.split()))
    assert len(n)>=15 and n[6]==0
    E=[n[2],n[3],*n[7:-1:2]]
    S=[n[4],n[5],*n[8:-1:2]]
    v=[0]*128
    for x in (0,1,2,4,8,16,32,64):v[x]=1
    for x,s in zip(E,S):
        assert not v[x] and s in (-1,1)
        v[x]=s
    a=[(130-u)%3-1 for u in H(v)]
    assert sum(bool(x) for x in a)==n[-1]
    A=H(a)
    if max(A)>-min(A): A=[-x for x in A]
    peak=A.index(min(A))
    colors={}
    for j in range(7):
        mask=1<<j
        old=tuple(int(bool(x&mask)) for x in (*E[:5],peak))
        new=tuple(int(bool(x&mask)) for x in E[5:])
        colors.setdefault(old,set()).add(new)
    if all(len(s)==1 for s in colors.values()):return ('static',row)
    env={k:v for k,v in os.environ.items() if not k.startswith('R7_')}
    env['R7_LIST_POS']='1'
    def keys(exe):
        s=subprocess.check_output([exe,*map(str,n[:-1])],env=env,text=True)
        return tuple(line for line in s.splitlines() if line.startswith('positive-id='))
    if keys(sys.argv[1])==keys(sys.argv[2]):return ('lists',row)
    return ('rerun',row)

if __name__=='__main__':
    assert len(sys.argv)==4
    rows=Path(sys.argv[3]).read_text().splitlines()
    assert len(rows)==len(set(rows))
    c=Counter()
    with ThreadPoolExecutor(max_workers=4) as p:
        for status,row in p.map(audit,rows):
            c[status]+=1
            print(status,row)
    print(sorted(c.items()),file=sys.stderr)
