#!/usr/bin/env python3
"""Exact finite-field controls for projected-share signed-envelope theory.
Synthetic integers only. No cryptographic primitive, key, service, or network.
"""
from itertools import combinations, product
from fractions import Fraction
from random import Random

def poly_mod(a,b):
    while a and a.bit_length()>=b.bit_length():
        a ^= b<<(a.bit_length()-b.bit_length())
    return a

class Field:
    def __init__(self,lam,mod):
        self.lam=lam;self.mod=mod;self.q=1<<lam
        assert mod.bit_length()==lam+1 and mod&1
        for d in range(1,lam//2+1):
            assert all(poly_mod(mod,(1<<d)|z|1) for z in range(0,1<<d,2))
        for g in range(2,self.q):
            x=1;e=[]
            while not e or x!=1:
                e.append(x)
                x=poly_mod(sum_poly_mul(x,g),mod)
            if len(e)==self.q-1:break
        assert len(e)==self.q-1 and len(set(e))==self.q-1
        self.exp=e*2
        self.log=[0]*self.q
        for i,x in enumerate(e):self.log[x]=i
    def mul(self,a,b):
        return 0 if not a or not b else self.exp[self.log[a]+self.log[b]]
    def inv(self,a):
        assert a
        return self.exp[self.q-1-self.log[a]]
    def eval(self,P,x):
        y=0
        for a in reversed(P):y=self.mul(y,x)^a
        return y

def sum_poly_mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    return r

def solve(F,rows,n):
    A=[r[:] for r in rows];piv=[];rank=0
    for j in range(n):
        k=next((i for i in range(rank,len(A)) if A[i][j]),None)
        if k is None:continue
        A[k],A[rank]=A[rank],A[k]
        inv=F.inv(A[rank][j]);A[rank]=[F.mul(inv,x) for x in A[rank]]
        for i in range(len(A)):
            if i!=rank and A[i][j]:
                c=A[i][j];A[i]=[x^F.mul(c,y) for x,y in zip(A[i],A[rank])]
        piv.append(j);rank+=1
        if rank==len(A):break
    assert all(not r[-1] or any(r[:-1]) for r in A)
    ans=[0]*n
    for i,j in enumerate(piv):ans[j]=A[i][-1]
    return ans

def powers(F,x,n):
    out=[1]
    for _ in range(n-1):out.append(F.mul(out[-1],x))
    return out

def interpolate(F,xs,ys):
    n=len(xs)
    return solve(F,[powers(F,x,n)+[v] for x,v in zip(xs,ys)],n)

def encode(F,t,X):
    xs=list(range(len(X)))
    P=interpolate(F,xs[:t],X[:t])
    B=[x^F.eval(P,i) if i>=t else 0 for i,x in enumerate(X)]
    assert [F.eval(P,i)^w for i,w in enumerate(B)]==X
    return P,B

def recover(F,t,e,selected,X,B):
    assert len(X)==len(selected)==t+2*e and len(set(selected))==len(selected)
    Y=[x^B[i] for i,x in zip(selected,X)]
    rows=[]
    for i,y in zip(selected,Y):
        R=powers(F,i,t+e)
        rows.append(R+[F.mul(y,R[j]) for j in range(e)]+[F.mul(y,R[e])])
    s=solve(F,rows,t+2*e)
    N=s[:t+e];E=s[t+e:]+[1]
    # Monic division, including rank-deficient locator when fewer than e faults.
    Q=[0]*t;r=N[:]
    for i in range(t+e-1,e-1,-1):
        d=i-e;c=r[i];Q[d]=c
        for j in range(e+1):r[d+j]^=F.mul(c,E[j])
    assert not any(r)
    assert sum(F.eval(Q,i)!=y for i,y in zip(selected,Y))<=e
    return Q

def raw_bits(P,f,lam,k):
    word=sum(c<<(lam*j) for j,c in enumerate(P[f:]))
    assert k<=lam*(len(P)-f)
    return word & ((1<<k)-1)

def pack(fields,lam):
    word=sum(c<<(lam*j) for j,c in enumerate(fields))
    assert all(0<=c<1<<lam for c in fields)
    return word.to_bytes((len(fields)*lam+7)//8,"little")

def unpack(buf,n,lam):
    assert len(buf)==(n*lam+7)//8
    w=int.from_bytes(buf,"little")
    assert w<1<<(n*lam)
    return [(w>>(j*lam))&((1<<lam)-1) for j in range(n)]

def small_exact():
    q=8;F=Field(3,0b1011);n=5;t=2;e=1;s=4;f=1
    count=0
    for P in product(range(q),repeat=t):
        P=list(P)
        for S in combinations(range(n),s):
            X=[F.eval(P,i) for i in S]
            assert recover(F,t,e,S,X,[0]*n)==P;count+=1
            for j in range(s):
                for diff in range(1,q):
                    Y=X[:];Y[j]^=diff
                    assert recover(F,t,e,S,Y,[0]*n)==P;count+=1
    # Exhaust the entire source/helper space and all single exposed positions.
    # Every fixed (helper,X_i) has every possible high coefficient exactly once.
    seen=set()
    for X0 in product(range(q),repeat=n):
        P,B=encode(F,t,list(X0));k=raw_bits(P,f,3,3)
        S=tuple(B[t:])
        for i,x in enumerate(X0):
            item=(S,i,x,k);assert item not in seen;seen.add(item)
    assert len(seen)==q**n*n
    return count,len(seen)

def fixture():
    F=Field(10,(1<<10)|(1<<3)|1)
    rng=Random(324)
    n=64;t=32;s=56;e=12;f=4;K=256
    rounds=0
    for bad in (0,1,2,5,11,12):
        for _ in range(4):
            X=[rng.getrandbits(256)&1023 for i in range(n)]
            P,B=encode(F,t,X)
            S=sorted(rng.sample(range(n),s))
            Y=[X[i] for i in S]
            for j in rng.sample(range(s),bad):Y[j]^=rng.randrange(1,F.q)
            recovered=recover(F,t,e,S,Y,[0]*t+unpack(pack(B[t:],10),n-t,10))
            assert recovered==P and raw_bits(P,f,10,K)==raw_bits(recovered,f,10,K)
            rounds+=1
    # Exact Vandermonde determinant product control across every f-set.
    vv=0
    mul=F.mul
    for a,b,c,d in combinations(range(64),4):
        det=mul(mul(mul(a^b,a^c),mul(a^d,b^c)),mul(b^d,c^d))
        assert det!=0
        vv+=1
    assert vv==635376
    lo=Fraction((n-t)*K,t-f)
    alpha=(K+(t-f)-1)//(t-f)
    assert lo==Fraction(2048,7) and (lo.numerator+lo.denominator-1)//lo.denominator==293
    assert alpha==10 and (t-f)*alpha-K==24
    assert (n-s+2*e+1)==33 and Fraction(n-f+1,2)<33
    assert (n-t)*alpha//8==40
    assert 64*1088+16+40+3309==72997
    assert 64*1088+16+1024+3309==73981
    return rounds,vv

if __name__=='__main__':
    print('small exact RS reconstructions and exposure-support tuples:',small_exact())
    print('GF(1024) fixture decoder runs and all 4-row determinants:',fixture())
    print('fixture: 40 helper bytes, 72997 signed bytes, 256-bit ideal prekey projection')
