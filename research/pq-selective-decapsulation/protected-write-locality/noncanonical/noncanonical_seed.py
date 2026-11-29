#!/usr/bin/env python3
"""Exact same-API noncanonical width-5 witness and alternating padding checks."""
from collections import deque

BASE={
 0:(0,0),1:(0,1),2:(0,2),3:(0,3),4:(0,4),5:(0,5),6:(1,7),
 9:(1,1),10:(1,7),11:(1,5),12:(0,6),13:(1,0),14:(1,3),15:(1,2),
 16:(1,6),17:(1,2),18:(0,6),19:(1,0),20:(1,7),21:(1,5),
 23:(1,4),24:(1,7),25:(1,3),27:(1,1),29:(1,4),30:(1,7),31:(1,6)
}

def before_after(b,s,phase,j):
    """Independent absolute predecessor-bitmask rule."""
    i,t=s
    if not (0<=phase<2 and 0<=j<b):return None
    old=(1<<(i*b))-1 | (t<<(i*b))
    req=(1<<(phase*b))-1
    bit=1<<(phase*b+j)
    if old & bit or old & req != req:return None
    q=old|bit;full=(1<<b)-1
    return (1,q>>b) if q & full==full else (0,q)

def base_commit(x,j):
    y=before_after(3,BASE[x],BASE[x][0],j)
    if y is None:return None
    return next(x^(1<<u) for u in range(5) if BASE.get(x^(1<<u))==y)

def interpret(b,code):
    if code<0 or code>=1<<(2*b-1):return None
    extra=b-3;full=(1<<extra)-1
    x=code&31;A=(code>>5)&full;B=code>>(5+extra)
    if x not in BASE:return None
    i,t=BASE[x]
    if i==0:return (0,t | A<<3) if B==0 else None
    if A==full:return (1,t | B<<3)
    if t==0 and B==0:return (0,7 | A<<3)
    return None

def commit(b,code,op):
    a=interpret(b,code)
    if a is None:return False,code
    phase,j=op
    i,t=a
    if phase!=i or not 0<=j<b or t>>j&1:return False,code
    if j<3:
        x=code&31
        assert BASE[x][0]==i
        y=base_commit(x,j)
        assert y is not None
        return True,(code&~31)|y
    return True,code^(1<<(5+(b-3)*phase+j-3))

def check():
    assert BASE[0]==(0,0)
    seen={0};q=deque([0]);base_arcs=0
    while q:
        x=q.popleft()
        for j in range(3):
            y=base_commit(x,j)
            if y is None:continue
            base_arcs+=1
            assert (x^y).bit_count()==1
            if y not in seen:
                seen.add(y);q.append(y)
    assert len({BASE[x] for x in seen})==15
    assert {(0,v) for v in range(7)}|{(1,v) for v in range(8)}==set(BASE.values())
    for x,s in BASE.items():
        for j in range(3):
            y=base_commit(x,j)
            t=before_after(3,s,s[0],j)
            assert (t is None)==(y is None)
            if t is not None:assert BASE[y]==t and (x^y).bit_count()==1
    print('width 5 prototype: table rows',len(BASE),'reachable',len(seen),'reachable arcs',base_arcs)
    total=0
    for b in range(3,8):
        codes={x:s for x in range(1<<(2*b-1)) if (s:=interpret(b,x)) is not None}
        assert len(set(codes.values())) == 2**(b+1)-1
        for x,s in codes.items():
            for phase in range(-1,3):
                for j in range(-1,b+1):
                    t=before_after(b,s,phase,j)
                    ok,y=commit(b,x,(phase,j))
                    assert ok==(t is not None)
                    assert codes[y]==(t if ok else s)
                    assert (x^y).bit_count()==int(ok)
                    total+=1
    print('all exact padded online comparisons for b=3..7:',total)

if __name__=='__main__':
    check()
