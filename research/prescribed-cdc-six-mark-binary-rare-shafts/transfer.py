"""Exact joint two-bit rare load and clipped pinned cuts, all-depth closure."""
from collections import deque, Counter
from itertools import product

HUES=(1,2,3)
FIRST=((1,0,0,0,1,0,0,0,1),(0,1,1,0))
FULL=(15,)*9

def shift(X,d):
    return sum(1<<(q^d) for q in range(4) if X>>q&1)

def compose(S,letter):
    R,C=S
    def entry(a,c):
        out=0
        for b in HUES:
            if b!=c:out|=shift(R[(a-1)*3+b-1],(b^c) if letter else 0)
        return out
    def pinned(a,c):
        return min(4,*(C[2*a+b]+(letter!=b)+(b!=c) for b in (0,1)))
    return (tuple(entry(a,c) for a,c in product(HUES,repeat=2)),
            tuple(pinned(a,c) for a,c in product((0,1),repeat=2)))

def eval_word(w):
    S=FIRST
    for x in w:S=compose(S,int(x))
    return S

def literal(w):
    """Independent brute assignment of all internal shaft hues and cut pins."""
    out=[]
    for a,b in product(HUES,repeat=2):
        K=0
        choices=[()] if len(w)==0 else product(HUES,repeat=len(w)-1)
        for inside in choices:
            if not w and a!=b:continue
            U=(a,*inside,b) if w else (a,)
            if any(p==q for p,q in zip(U,U[1:])):continue
            s=0
            for f,x,y in zip(w,U,U[1:]):
                if f=='1':s^=x^y
            K|=1<<s
        out.append(K)
    C=[]
    for a,b in product((0,1),repeat=2):
        c=4
        for pins in product((0,1),repeat=len(w)):
            P=(a,*pins,b)
            z=sum(int(x!=y) for x,y in zip(P,P[1:]))
            z+=sum(int(f)!=x for f,x in zip(w,pins))
            c=min(c,z)
        C.append(c)
    return tuple(out),tuple(C)

def projected(R):
    def scalar(q):return int(bool(q&3))+2*int(bool(q&12))
    return tuple(map(scalar,R))

def census():
    known={FIRST:''}
    Q=deque([FIRST])
    while Q:
        S=Q.popleft()
        for d in (0,1):
            T=compose(S,d)
            if T not in known:
                known[T]=known[S]+str(d)
                Q.append(T)
    Z=list(known)
    assert len(Z)==42
    assert len({(projected(R),C) for R,C in Z})==42
    assert all(literal(w)==S for S,w in known.items())
    assert max(map(len,known.values()))==8
    a=[len(w) for (R,C),w in known.items() if R!=FULL]
    b=[len(w) for (R,C),w in known.items() if projected(R)!=(3,)*9]
    assert (len(a),max(a),len(b),max(b))==(22,5,14,4)
    lang=[]
    for k in range(1,7):
        S=[]
        for x,L in product((0,1),product((1,2),repeat=k)):
            w=''.join(str(x^(j&1))*l for j,l in enumerate(L))
            R,_=eval_word(w)
            S.append((R!=FULL,projected(R)!=(3,)*9))
        lang.append((sum(u for u,v in S),sum(v for u,v in S)))
    assert lang==[(4,4),(8,6),(10,4),(2,0),(2,0),(0,0)]
    return known

if __name__=='__main__':
    from pathlib import Path
    K=census()
    ws=list(K.values())
    assert ws==Path(__file__).with_name('WORDS.txt').read_text().splitlines()
    print('42 exact full states and 42 scalar states, max shortest length 8')
    print('22 nonfull F4 states length <=5, 14 nonfull scalar states length <=4')
    print('independent literal controls 42, shortest-depth histogram',sorted(Counter(map(len,ws)).items()))

