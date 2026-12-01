"""Toy exact affine-fibre and persistence controls, no crypto implementation."""
from collections import Counter
from itertools import product
from random import Random

def lin(x,a):return (x&a).bit_count()&1
def rank(rows):
    d={}
    for a in rows:
        while a:
            k=a.bit_length()
            if k not in d:d[k]=a;break
            a^=d[k]
    return len(d)

def check(accepted,targets,width):
    r=rank(accepted+targets)-rank(accepted)
    F={}
    for x in range(1<<width):
        v=tuple(lin(x,a) for a in accepted);t=tuple(lin(x,a) for a in targets)
        F.setdefault(v,Counter())[t]+=1
    assert all(len(c)==1<<r and len(set(c.values()))==1 for c in F.values())

def structure(g,epochs):
    U=[[(1<<(2*(e*g+j)))|(1<<(2*(e*g+j)+1)) for j in range(g)] for e in range(epochs)]
    W=[u[0]^v for u in U for v in u[1:]]
    S=[u[0] for u in U]
    return W,S,U

def mixed():
    total=0
    for G,H in ((2,2),(3,1),(4,1)):
        W,S,U=structure(G,H)
        n=2*G*H
        for pattern in product(range(2),repeat=G*H):
            leaks=[1<<(2*i+b) for i,b in enumerate(pattern)]
            O=W+leaks
            assert rank(O+S)==rank(O)+H
            check(O,S,n);total+=1
    return total

def adaptive():
    R=Random(66442)
    W,S,U=structure(2,2);n=8
    check(W+[S[0]^S[1]],S,n)
    assert all(rank(W+[S[0]^S[1],s])==rank(W+[S[0]^S[1]])+1 for s in S)
    assert rank(W+[S[0]^S[1]]+S)==rank(W+[S[0]^S[1]])+1
    for _ in range(75):
        h={}
        seeds=[R.randrange(1,1<<n) for _ in range(8)]
        for x in range(1<<n):
            O=W[:];hist=[];obs=tuple(lin(x,a) for a in W)
            for j,k in enumerate(seeds):
                a=k^((sum(obs)+sum(b for _,b in hist if b>=0))%(1<<n))
                if rank(O+[a]+S)==rank(O+[a])+len(S):
                    O.append(a);hist.append((a,lin(x,a)))
                else:hist.append((a,-1))
            h.setdefault((obs,tuple(hist)),Counter())[tuple(lin(x,s) for s in S)]+=1
        assert all(len(C)==4 and len(set(C.values()))==1 for C in h.values())

def reset():
    # Behavioral distinction of every unordered history, and high-water model.
    T=10;D=set()
    for history in range(1<<T):
        decision=tuple(not(history>>e&1) for e in range(T));D.add(decision)
    assert len(D)==1<<T
    counter=-1;out=[]
    for epoch,sig_ok,right_audience,crash_after_commit in [
        (2,1,0,0),(2,1,1,1),(2,1,1,0),(3,0,1,0),(4,1,1,0),(1,1,1,0),(4,1,1,0)]:
        if not sig_ok or not right_audience or epoch<=counter:continue
        counter=epoch
        if crash_after_commit:continue
        out.append(epoch)
    assert out==[4] and counter==4
if __name__=='__main__':
    k=mixed();adaptive();reset()
    print('PASS',k,'mixed exposure patterns, 75 exhaustive adaptive affine controls, monotone crash/realm controls')
