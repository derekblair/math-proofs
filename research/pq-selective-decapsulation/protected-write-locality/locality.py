#!/usr/bin/env python3
"""Exact controls for canonical bit-write locality of synthetic admissions."""
from itertools import combinations, permutations

SEED_16 = (7,56,196,56,134,56,196,56,7,112,140,112,134,112,140,97)

def clog(n):
    assert n >= 1
    return (n-1).bit_length()

def gray(i):
    return i ^ (i >> 1)

def ungray(x):
    a = 0
    while x:
        a ^= x
        x >>= 1
    return a

def elements(x):
    return tuple(i for i in range(x.bit_length()) if x & (1 << i))

def data_mask(bits, subset):
    return sum(1 << j for i,j in enumerate(bits) if subset >> i & 1)

def all_states(m,b):
    full = (1<<b)-1
    return [(i,s) for i in range(m) for s in range(full+int(i==m-1))]

def step(m,b,ideal,op):
    i,s = ideal
    j,k = op
    if j != i or not 0 <= k < b or s >> k & 1:
        return False,ideal
    t = s | (1<<k)
    return True, (i+1,0) if t == (1<<b)-1 and i+1<m else (i,t)

def reference_step(m,b,ideal,op):
    """Independent full prerequisite-bitmap specification, not layer rule."""
    i,s = ideal
    live = (1<<(i*b))-1 | (s << (i*b))
    j,k = op
    if not (0 <= j < m and 0 <= k < b):
        return False,ideal
    q = 1<<(j*b+k)
    ok = not (live&q) and live & ((1<<(j*b))-1) == (1<<(j*b))-1
    if not ok:
        return False,ideal
    live |= q
    for stage in range(m):
        sub = (live>>(stage*b)) & ((1<<b)-1)
        if sub != (1<<b)-1 or stage == m-1:
            return True,(stage,sub)
    raise AssertionError

def encode2(b,ideal):
    i,s = ideal
    return gray(i)<<b | (s ^ (((1<<b)-1) if i&1 else 0))

def decode2(m,b,code):
    if not 0 <= code < 1 << (b+clog(m)):return None
    i = ungray(code>>b)
    full = (1<<b)-1
    s = code&full ^ (full if i&1 else 0)
    if i>=m or (s==full and i+1<m):return None
    return i,s

def transact2(m,b,code,op):
    ideal=decode2(m,b,code)
    if ideal is None:return False,code
    ok,y=step(m,b,ideal,op)
    return ok,encode2(b,y) if ok else code

def face_origins(directions):
    v=0;origins=[]
    for D in directions:
        origins.append(v)
        v ^= D
    return origins

def valid_banks(b,d,directions):
    if not directions or any(D.bit_count()!=b or D >= 1<<d for D in directions):
        return False
    start=face_origins(directions)
    for i,Di in enumerate(directions):
        for j in range(i+1,len(directions)):
            Dj=directions[j]
            if j==i+1:
                if Di&Dj:return False
            elif not ((start[i]^start[j])&~(Di|Dj)):
                return False
    return True

def gray_banks(m,b):
    k=clog(m+1)
    A=((1<<(b-1))-1)<<k
    B=A<<(b-1)
    D=[(gray(i)^gray(i+1)) | (B if i&1 else A) for i in range(m)]
    return k+2*(b-1),D

def seed16(b):
    assert b>=3
    A=((1<<(b-3))-1)<<8
    B=A<<(b-3)
    return 2*b+2,[D | (B if i&1 else A) for i,D in enumerate(SEED_16)]

def encode1(directions,origins,ideal):
    i,s=ideal
    return origins[i]^data_mask(elements(directions[i]),s)

def decode1(b,directions,origins,code):
    for i in range(len(directions)-1,-1,-1):
        D=directions[i];diff=code^origins[i]
        if not diff&~D:
            s=sum(1<<j for j,x in enumerate(elements(D)) if diff>>x&1)
            assert i==len(directions)-1 or s!=(1<<b)-1
            return i,s
    return None

def transact1(b,directions,origins,code,op):
    ideal=decode1(b,directions,origins,code)
    if ideal is None:return False,code
    ok,y=step(len(directions),b,ideal,op)
    return ok,encode1(directions,origins,y) if ok else code

def search_one_slack(b,target=8,explicit=False):
    """Depth-first complete once first banks fixed by a coordinate relabeling.
    No orbit pruning; optional independent materialized vertex intersections.
    """
    d=2*b+1;allbits=(1<<d)-1
    A=(1<<b)-1;B=A<<b
    nodes=0
    def face(v,D):
        bits=elements(D)
        return {v^data_mask(bits,s) for s in range(1<<b)}
    def rec(P):
        nonlocal nodes
        nodes+=1
        if len(P)==target:return P
        prevmask,prevv=P[-1]
        v=prevv^prevmask
        complement=allbits^prevmask
        for omit in elements(complement):
            D=complement^ (1<<omit)
            if explicit:
                new=face(v,D)
                valid=all(not new.intersection(face(u,E)) for E,u in P[:-1])
                assert set(face(prevv,prevmask)) & new == {v}
            else:
                valid=all((v^u)&~(D|E) for E,u in P[:-1])
            if valid:
                q=rec(P+[(D,v)])
                if q:return q
        return None
    return rec([(A,0),(B,A)]),nodes

def exhaust_history_two_width_two():
    # 7 semantic states in d=3, fix initial code 0 by XOR. All arbitrary
    # subsets of at most eight codes with at most one duplicated semantic.
    assert len(all_states(2,2))==7
    states=all_states(2,2)
    succ=[{states.index(y) for j in range(2) for k in range(2)
              if (p:=step(2,2,x,(j,k)))[0] and (y:=p[1]) is not None}
          for x in states]
    n=0
    def check(f):
        return all(t in {f[i^(1<<j)] for j in range(3)}
                 for i,s in enumerate(f) if s>=0 for t in succ[s])
    for choices in permutations(range(1,8),6):
        f=[-1]*8
        f[0]=0
        for j,p in enumerate(choices,1):f[p]=j
        assert not check(f); n+=1
        spare=f.index(-1)
        for same in range(7):
            f[spare]=same
            assert not check(f); n+=1
    return n

def audit_codec1(dirs,b,d):
    m=len(dirs)
    assert valid_banks(b,d,dirs)
    starts=face_origins(dirs)
    labels={}
    for phase,mask in enumerate(dirs):
        for sub in range(1<<b):
            code=starts[phase]^data_mask(elements(mask),sub)
            if sub==(1<<b)-1 and phase<m-1:
                state=(phase+1,0)
            else:state=phase,sub
            assert labels.setdefault(code,state)==state
    assert len(labels)==1+m*((1<<b)-1)
    assert set(labels.values())==set(all_states(m,b))
    n=0
    for code,x in labels.items():
        assert encode1(dirs,starts,x)==code
        assert decode1(b,dirs,starts,code)==x
        for j in range(-1,m+1):
            for k in range(-1,b+1):
                ok,y=reference_step(m,b,x,(j,k))
                a,c=transact1(b,dirs,starts,code,(j,k))
                n+=1
                assert (a,c)==(ok,encode1(dirs,starts,y))
                assert (c^code).bit_count()==int(ok)
    for code in set(range(1<<d))-labels.keys():
        assert decode1(b,dirs,starts,code) is None
    return n

def audit_codec2(m,b):
    canon=all_states(m,b)
    d=b+clog(m)
    labels={encode2(b,x):x for x in canon}
    assert len(labels)==len(canon)==1+m*((1<<b)-1)
    assert all(0<=q<1<<d for q in labels)
    n=0
    for code,x in labels.items():
        assert decode2(m,b,code)==x
        for j in range(-1,m+1):
            for k in range(-1,b+1):
                ok,y=reference_step(m,b,x,(j,k))
                a,c=transact2(m,b,code,(j,k))
                n+=1
                assert (a,c)==(ok,encode2(b,y))
                assert (c^code).bit_count() <= 2*int(ok)
    for code in set(range(1<<d))-labels.keys():
        assert decode2(m,b,code) is None
    assert decode2(m,b,-1) is None and decode2(m,b,1<<d) is None
    return n

def audit_directed_lift():
    next_states={0:(1,2),1:(2,),2:()}
    decode=(0,1,2,2)  # physical integer order 00,01,10,11
    for x,s in enumerate(decode):
        for t in next_states[s]:
            assert any(decode[x^(1<<j)]==t for j in range(2))
    # An undirected semantic triangle cannot map injectively to a bipartite cube.
    assert not any(a!=b and b!=c and a!=c
                   for a in range(2) for b in range(2) for c in range(2))

def main():
    audit_directed_lift()
    expected=(18,48,92,150,222,308,408)
    for b,num in enumerate(expected,1):
        a,n=search_one_slack(b)
        q,k=search_one_slack(b,explicit=True)
        assert a is None and q is None and n==k==num
    print('no eight layers: unpruned (mask/explicit-face agree)',expected)
    assert not valid_banks(2,4,[3,12,3,12])
    assert not valid_banks(3,8,list(SEED_16[:-1])+[SEED_16[-2]])
    x1=0
    for b in range(1,5):
        for m in range(1,9):
            d,D=gray_banks(m,b)
            x1+=audit_codec1(D,b,d)
    for b in range(3,6):
        d,D=seed16(b)
        x1+=audit_codec1(D,b,d)
    x2=sum(audit_codec2(m,b) for m in range(1,17) for b in range(1,6))
    d,D=seed16(32)
    assert d==66 and valid_banks(32,d,D)
    assert clog(1+16*((1<<32)-1))==36
    print('online reference comparisons',x1,x2)
    print('16-layer seed (b=3,d=8) and padded (b=32,d=66) pass')
    print('noncanonical b=2, d=3 impossible; enumerated',exhaust_history_two_width_two())

if __name__=='__main__':
    main()
