#!/usr/bin/env python3
"""Exact arithmetic controls for two separate Q8 structural reductions."""
from itertools import combinations, product
from math import comb
from collections import Counter
import json
from pathlib import Path

N=8
V=range(1<<N)
Q=[(v,v^1<<i) for v in V for i in range(N) if not (v>>i&1)]
def bit(a): return a.bit_count()&1
def edge(a,b): return tuple(sorted((a,b)))
def squares(n):
    for i,j in combinations(range(n),2):
        for v in range(1<<n):
            if (v>>i&1) or (v>>j&1): continue
            x=v^1<<i; y=v^1<<j; z=x^1<<j
            yield i,j,((v,x),(y,z),(v,y),(x,z))

def minima(e,n):
    a,b=divmod(e,n)
    return n*comb(a,2)+b*a

def capacities(H):
    S=[comb(8,k) for k in range(8)]
    ii=(0,2,4,6)
    ups=[ [max(e for e in range(S[k]*(8-k)+1) if minima(e,S[k+l])<=b)
           for b in range(7*H+1)] for k in ii for l in (0,1)]
    # The capacities only check necessary local center budgets.
    rows=[]
    splits=0
    for h in range(H+1):
        best=-1
        for a in range(h+1):
            for b in range(h-a+1):
                for c in range(h-a-b+1):
                    d=h-a-b-c
                    B=(a,0,3*b,6*a,5*c,4*b,7*d,2*c)
                    best=max(best,sum(min(ups[i][B[i]],ups[i+1][B[i+1]]) for i in ii))
                    splits+=1
        rows.append(best)
    return rows,splits

def test_template():
    # Translation changes coordinate parity b_i by parity(t) xor t_i.
    shifts={tuple(bit(t)^((t>>i)&1) for i in range(8)):t for t in V}
    assert len(shifts)==256
    for b,t in shifts.items():
        assert all((bit(v)^b[i])==bit((v^t) & ~(1<<i)) for v in V for i in range(N) if not (v>>i&1))
    M={e for e in Q if e[0].bit_count()&1}
    O=set(Q)-M
    w=Counter()
    for _,_,edges in squares(8):
        opt=[e for e in edges if e in O]
        assert len(opt)==2
        common=set(opt[0])&set(opt[1])
        assert len(common)==1
        k=common.pop().bit_count()
        for e in edges:
            if e in M:w[e,k]+=1
    for u,v in M:
        j=u.bit_count()
        assert w[(u,v),j-1]==j and w[(u,v),j+2]==7-j
        assert sum(w[(u,v),k] for k in range(9))==7
    assert sum(min(comb(6,i),comb(6,i+1)) for i in (0,2,4))==22
    assert sum(min(comb(6,i),comb(6,i+1)) for i in (1,3,5))==22

def s3(d): return comb(d,3)
def a(d): return s3(d)-6*d+20
def b(d): return s3(d)-10*d+40

def check_square_table():
    a,b,c,d=((0,1),(2,3),(0,2),(1,3))
    all_edges=(a,b,c,d)
    def tp(edges):
        if len(edges)!=2:return str(len(edges))
        u,v=edges
        return 'adj' if set(u)&set(v) else 'opp'
    for M in ({u,v} for u in (a,b) for v in (c,d)):
        for s in range(16):
            G={e for i,e in enumerate(all_edges) if s>>i&1}
            X=G^M
            if tp(list(G)) in ('0','opp'): assert tp(list(X))=='adj'
            if tp(list(G))=='adj':
                assert tp(list(X))==('0' if G==M else '4' if not G&M else 'opp')
            if len(G)&1: assert len(X)&1
            A=sum(bool(set(u)&set(v)) for u,v in combinations(X,2))
            assert len(X)-(len(X)&1)-A=={'adj':1,'opp':2}.get(tp(list(X)),0)

def check_dual():
    b=(-2,4,-5,1,-6,0,-5,1,-2)
    alpha=(0,-3,3,-1,1,1,-1,3,-3)
    assert sum(comb(8,l)*v for l,v in enumerate(b))==-608
    assert all(alpha[l]+alpha[l+1]==0 for l in (1,3,5,7))
    p=lambda g,x: ((g-5)*(g-6)+(x-2)*(x-3))//2
    slacks=[]
    for l in range(9):
        k=8-l if l&1 else l
        for h in range(k+1):
            for s in range(9-k):
                g=k-h+s;x=h+s
                u=p(g,x)-b[l]-alpha[l]*h-(0 if l&1 else g)
                assert u>=0
                if l==1 and s==1: assert u==h*(h-1)
                if l==0: assert u+max(0,2*comb(s,2)-2*s)>=2
                slacks.append(u)
    assert 589-6*91==43 and 589-6*92==37
    print('coupled degree dual verified on',len(slacks),'local states; E41 forces >=92 holes')

def check_wedge_dual():
    y=(-3696,1056,-5328,368,-6090,-1116,-7128,-3750,-8976,
       -576,-576,-546,-264,528,104,-744,-2007,1320)
    z=(-264,-528,0,-528,-424,-342,-372,-318,-669)
    assert max(z)<=0
    assert sum(u*v for u,v in zip(y,[comb(8,l) for l in range(9)]+[0]*8+[683]))==50380
    count=0
    for l in range(9):
        k=8-l if l&1 else l
        for h in range(k+1):
            for s in range(9-k):
                g=k-h+s;x=h+s
                H=h*(l&1)
                P=((g-5)*(g-6)+(x-2)*(x-3))//2
                eq=[int(l==u) for u in range(9)]
                eq += [h*(int(l==u)-int(l==u+1)) for u in (1,3,5,7)]
                eq += [s*(int(l==u)-int(l==u+1)) for u in (0,2,4,6)]
                eq += [g*int(not l&1)]
                ub=[P-6*H]
                ub += [comb(s,2)*(l==u)-h*s*(l==(u-1 if u&1 else u+1)) for u in range(8)]
                assert sum(a*b for a,b in zip(eq,y))+sum(a*b for a,b in zip(ub,z))<=1800*H
                count+=1
    assert 50380+264*512==4*46387
    assert 4*(450*97+66*41)<4*46387<=4*(450*98+66*41)
    print('sharpened wedge dual verified on',count,'local states; E41 forces >=98 holes')

def fixture_wedges(E,M):
    H=Counter(v for e in M-E for v in e)
    S=Counter(v for e in E-M for v in e)
    for i in range(8):
        j=i-1 if i&1 else i+1
        assert sum(comb(S[v],2) for v in V if v.bit_count()==i)<=sum(H[v]*S[v] for v in V if v.bit_count()==j)

def fixture(name,F):
    E=set(F)
    assert E<=set(Q) and len(E)==682
    S=list(squares(8))
    h=Counter(sum(e in E for e in sq) for _,_,sq in S)
    assert not h[4] and h[1]+h[2]+h[3]+h[0]==1792
    adj=opp=0
    def even(x): return not x&1
    for i,j,sq in S:
        ki=(sq[0] in E)+(sq[1] in E)
        kj=(sq[2] in E)+(sq[3] in E)
        if (ki,kj) in ((2,0),(0,2)):opp+=1
        if (ki,kj)==(1,1):adj+=1
    assert h[2]==adj+opp
    rows=[]
    # Measure the globally best template by selecting each directional parity separately.
    holes=[]
    for i in range(8):
        W=[v for v in V if not (v>>i&1)]
        T={v for v in W if edge(v,v^(1<<i)) in E}
        c=len(T); U=set(W)-T
        parity=Counter(bit(v) for v in T)
        holes.append(64-max(parity.values()))
        G=[]
        for k in (0,1):
            l=k<<i
            G.append({(u,v) for u,v in Q if u in W and v in W and edge(u^l,v^l) in E})
        X=G[0]^G[1]
        M=len(G[0])+len(G[1])
        z=sum(u in T and v in T for g in G for u,v in g)
        w=sum(u in U and v in U for g in G for u,v in g)
        assert not any(u in T and v in T for u,v in G[0]&G[1])
        di=0; ei=0
        for a0,b0,sq in S:
            if i not in (a0,b0):continue
            k1=(sq[0] in E)+(sq[1] in E)
            k2=(sq[2] in E)+(sq[3] in E)
            if even(k1+k2):
                ei+=1
                di+=(k1+k2==0)-((k1,k2) in ((0,2),(2,0)))
        assert di==z-w-7*(c-64)
        cut={edge(u,v) for u,v in Q if u in W and v in W and (u in T)!=(v in T)}
        assert ei==448-len(X^cut)
        pp=stars=0
        for g in G:
            d=Counter(v for s in g for v in s)
            stars+=sum(s3(d[v]) for v in W)
            pp+=sum(a(d[v]) for v in T)+sum(b(d[v]) for v in U)
            for p in (0,1):assert sum(s3(d[v]) for v in W if bit(v)==p)<=560
        assert stars==16*M-4*(z-w)+40*c-10240+pp
        # General integer form with actual 682 edge count.
        assert 4*(z-w)>=16*M+40*c-12480+pp
        assert len(X)>=z-w
        rows.append((c,len(X),ei,di,pp))
    assert sum(row[1] for row in rows)== h[1]+h[3]+2*adj
    assert sum(row[2] for row in rows)== 2*(h[0]+h[2])
    assert sum(row[3] for row in rows)== 2*(h[0]-opp)
    print(name,'hist',dict(sorted(h.items())),'opposite',opp,'adjacent',adj)
    print('  axes (connectors, disagreement, even_cross, signed_D, star_penalty):',rows)
    print('  per-axis chosen-template hole counts:',holes,'total',sum(holes),'least six sum',sum(sorted(holes)[:6]))
    direction_parities=[]
    for i in range(8):
        C=Counter(bit(u) for u,v in E if u^v==1<<i)
        direction_parities.append(min((p for p in range(2) if C[p]==max(C.values()))))
    M={e for e in Q if bit(e[0])==direction_parities[(e[0]^e[1]).bit_length()-1]}
    X=E^M
    shift=next(t for t in V if all((direction_parities[i]^bit(t)^(t>>i&1))==1 for i in range(8)))
    em={edge(u^shift,v^shift) for u,v in E}
    mm={edge(u^shift,v^shift) for u,v in M}
    assert mm=={e for e in Q if e[0].bit_count()&1}
    fixture_wedges(em,mm)
    r=Counter(v for f in X for v in f)
    B=0
    for _,_,sq in S:
        chosen=set(sq)&E
        if len(chosen)==2 and set.intersection(*map(set,chosen)):
            B+=len(chosen&M)==1
    assert len(X)==len(E)-512+2*sum(holes)
    assert sum(comb(r[v],2) for v in V)+h[0]+opp+2*B==7*len(X)-1792+h[0]+h[2]
    assert h[0]+h[2]>=1024-3*len(X)+h[0]+opp+2*B
    g=Counter(v for f in E for v in f)
    VG=sum((g[v]-5)*(g[v]-6)//2 for v in V)
    UX=sum((r[v]-2)*(r[v]-3)//2 for v in V)
    assert h[0]-opp==3*len(E)-2048+VG
    assert h[0]+h[2]==1024-3*len(X)+h[0]+opp+2*B+UX
    assert VG+UX>=len(E)-606
    print('  template disagreement:',len(X),'mixed adjacent squares:',B)

if __name__=='__main__':
    assert all(a(d)>=0 and b(d)>=0 for d in range(8))
    test_template()
    check_square_table()
    check_dual()
    check_wedge_dual()
    caps,sc=capacities(23)
    assert all(512-h+v<=682 for h,v in enumerate(caps[:23]))
    assert 512-23+caps[23]==683
    print('template maximum optional-edge budget through 23 holes:',caps,'exact compositions',sc)
    for name,data in json.loads(Path('fixtures.json').read_text()).items():
        edges=data.get('edges')
        if edges is None:
            mm=data['edgeMasks']
            assert all((mm[u]>>i&1)==(mm[v]>>i&1) for u,v in Q for i in [(u^v).bit_length()-1])
            edges=[(u,v) for u,v in Q if mm[u]&(u^v)]
        fixture(name, map(tuple,edges))
