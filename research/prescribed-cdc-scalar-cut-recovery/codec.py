#!/usr/bin/env python3
"""Lossless cap-state codec for typed DAG certificates (no solver needed)."""
import json
import sys

def projections(loads,k):
    r=k-1
    lo=(1<<r)-1
    labels=[]
    while loads:
        b=loads&-loads
        p,v=divmod(b.bit_length()-1,1<<r)
        labels.append((p,v))
        loads^=b
    assert labels
    for m in range(1,lo+1):
        f=0
        for p,v in labels:
            j=2*((p&m).bit_count()%2)+((v&m).bit_count()%2)
            f|=1<<j
        assert f in (1,2,12,13,14,15)
        yield f

def fixed(s):
    return {1:(0,1),2:(1,0),12:(1,1),13:(2,1),14:(1,2),15:(2,2)}[s]

def compress(F,k,cap,cuts):
    P=list(projections(F,k))
    assert len(P)==len(cuts)
    planes=[0]*(2*(cap-2))
    for j,(p,C) in enumerate(zip(P,cuts)):
        low=fixed(p)
        if p!=15 or cap==2:assert tuple(C)==low
        elif p==15:
            assert all(2<=d<=cap for d in C) and abs(C[0]-C[1])<=1
            for side,d in enumerate(C):
                for q in range(3,d+1):
                    planes[2*(q-3)+side]|=1<<j
    return planes

def hydrate(F,k,cap,planes):
    P=list(projections(F,k))
    assert len(planes)==2*(cap-2) and all(0<=a<(1<<len(P)) for a in planes)
    out=[]
    for j,p in enumerate(P):
        entries=list(fixed(p))
        for s in (0,1):
            for q in range(3,cap+1):
                h=(planes[2*(q-3)+s]>>j)&1
                if h:
                    assert p==15 and entries[s]==q-1
                    entries[s]+=1
        assert abs(entries[0]-entries[1])<=1
        out.append(entries)
    return out

def thresholds(cuts,cap):
    """T[side][r] is the word of masks whose cost at that side is <= r."""
    return [[sum(1<<j for j,p in enumerate(cuts) if p[s]<=r)
             for r in range(cap)] for s in (0,1)]

def merge_thresholds(A,B):
    """Exact capped fork for all masks at once using bitwise convolutions."""
    cap=len(A[0])
    out=[[0]*cap for _ in (0,1)]
    for s in (0,1):
        for r in range(cap):
            d=0
            for i in range(r+1):d|=A[s][i]&B[s][r-i]
            for i in range(r):d|=A[1-s][i]&B[1-s][r-1-i]
            out[s][r]=d
    return out

def context_caps(supports,k):
    """Exact armwise per-mask clipping caps for a fixed three-arm center."""
    assert len(supports)==3
    full=(1<<k)-1
    assert (supports[0]|supports[1]|supports[2])==full
    out=[[] for _ in supports]
    for m in range(1,1<<(k-1)):
        for i in range(3):
            # Opposite-side support implies at least one crossing.
            out[i].append(max(4-sum(bool(supports[j]&opposite)
                                for j in range(3) if j!=i)
                            for opposite in (m,full^m)))
    return out

def process(data,reverse):
    caps={"proper4":4,"full3":3,"full2":2}
    assert set(data["bases"])==set(caps)
    for type,rows in data["bases"].items():
        for row in rows:
            F=int(row["loads"],16)
            if reverse:
                row["cuts"]=hydrate(F,data["k"],caps[type],row.pop("cut_planes",[]))
            else:
                P=compress(F,data["k"],caps[type],row.pop("cuts"))
                if P:row["cut_planes"]=P
    return data

if __name__=="__main__":
    if len(sys.argv)!=3 or sys.argv[1] not in ("pack","unpack"):
        raise SystemExit("usage: codec.py pack|unpack certificate.json")
    with open(sys.argv[2],encoding="utf-8") as f:
        D=json.load(f)
    print(json.dumps(process(D,sys.argv[1]=="unpack"),sort_keys=True))
