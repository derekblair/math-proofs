from itertools import permutations
from collections import deque

I = (0, 1, 2)
S = (1, 0, 2)
T = (0, 2, 1)
Z = (0, 0)
BASE = (Z, Z, Z)
ONE = (BASE, I)

def pmul(p, q):
    return tuple(p[i] for i in q)

def pinv(p):
    return tuple(p.index(i) for i in I)

def lmul(z, w):
    i, j = z
    k, l = w
    return ((i + pow(2, j, 7)*k)%7, (j+l)%3)

def linv(z):
    i, j = z
    return ((-pow(2, (-j)%3, 7)*i)%7, (-j)%3)

def mul(g,h):
    p,s=g
    q,t=h
    ss=pinv(s)
    return (tuple(lmul(p[i],q[ss[i]]) for i in I), pmul(s,t))

def inv(g):
    p,s=g
    return tuple(linv(p[s[i]]) for i in I), pinv(s)

def power(g,n):
    h=ONE
    for _ in range(n):h=mul(h,g)
    return h

def lamp(i,p):
    L=list(BASE);L[i]=p
    return tuple(L),I

def comm(g,h):
    return mul(mul(g,h),mul(inv(g),inv(h)))

def conj(g,h):
    return mul(mul(g,h),inv(g))

def pure(s):return BASE,s

X=mul(lamp(2,(1,0)),pure(S))
Y=mul(lamp(0,(0,1)),pure(T))
assert inv(X)==power(X,13) and inv(Y)==power(Y,5)
assert power(X,8)==lamp(2,(1,0))
assert power(Y,4)==lamp(0,(0,1))
assert power(X,7)==pure(S) and power(Y,3)==pure(T)
# Exact witnesses in G', G'', G'''.
v=lamp(0,(0,1)); u=lamp(0,(1,0))
U=comm(v,u); W=comm(v,pure(S)); A=comm(pure(S),pure(T))
assert U==u and A[1]!=I and W[0]==((0,1),(0,2),Z)
D=comm(A,W)
assert D[0] in (((0,1),)*3,((0,2),)*3) and D[1]==I
assert comm(W,U)==u  # in G''
assert comm(D,u)!=ONE # in G''' because D and u are in G''.
# 3-element W and 7-element U in G' do not commute.
assert power(W,3)==ONE and power(U,7)==ONE and comm(W,U)!=ONE
# Faithful generation control (the algebraic argument is via the pure lamps).
seen={ONE}; queue=deque([ONE])
while queue:
    g=queue.popleft()
    for h in (X,Y):
        j=mul(g,h)
        if j not in seen:seen.add(j);queue.append(j)
assert len(seen)==21**3*6
def trace(marks,word,one,mul,inv):
    shore=0; pos=one; out=[(shore,pos)]
    for c in word:
        a=marks[int(c)]
        pos=mul(pos,a if shore==0 else inv(a));shore^=1
        out.append((shore,pos))
    return out

arms=('0121','1210','2012')
P=[trace((I,S,T),w,I,pmul,pinv) for w in arms]
assert all(len(set(p))==5 and p[-1]==P[0][-1] for p in P)
assert len(set(t for p in P for t in p[1:-1]))==9
assert P[0][-1]==(0,pmul(pmul(S,T),S))
G=[trace((ONE,X,Y),w,ONE,mul,inv)[-1][1] for w in arms]
R=tuple(mul(g,inv(G[0])) for g in G)
assert all(h[1]==I for h in R)

def find(k):
    def dfs(word,seen,shore,pos):
        for i,g in enumerate(R):
            if word and word[-1]==str(i):continue
            nxt=(1-shore,mul(pos,g if shore==0 else inv(g)))
            if len(word)+1==k:
                if nxt==(0,ONE) and word[0]!=str(i):return word+str(i)
            elif nxt not in seen:
                out=dfs(word+str(i),seen|{nxt},*nxt)
                if out:return out
    return dfs('',{(0,ONE)},0,ONE)
for k in (4,8,16,32):
    w=find(k)
    if w:break
assert w
W=''.join(arms[int(c)] if i%2==0 else arms[int(c)][::-1] for i,c in enumerate(w))
T0=trace((ONE,X,Y),W,ONE,mul,inv)
assert T0[-1]==T0[0] and len(set(T0[:-1]))==len(W)==4*k
print("PASS S3 length-4 theta, group",len(seen),"derived-length-four witness, actual dyadic",len(W))
print("compressed word",w,"actual word",W)

def ab_trace(w):
    x=y=0; t=0; P=[(t,x,y)]
    for c in w:
        x+=(1-2*t)*(c=='1')
        y+=(1-2*t)*(c=='2')
        t=1-t
        P.append((t,x,y))
    return P
def ab_theta(arms, modulus):
    X=list(map(ab_trace,arms))
    norm=lambda z:(z[0],z[1]%modulus,z[2]%modulus)
    assert all(norm(t[-1])==norm(X[0][-1]) for t in X)
    U=[norm(z) for t in X for z in t[1:-1]]+[norm(X[0][0]),norm(X[0][-1])]
    assert len(U)==len(set(U))
    return X
ab_theta(['0102','1210','2021'],3)
ab_theta(['01010120','12010212','21210201'],4)
B=['0102121201212102','1202120201012121','2121020201020210']
P=ab_theta(B,5)
assert len({p[-1] for p in P})==1
posts=[z for p in P for z in p]
assert max(x for t,x,y in posts)-min(x for t,x,y in posts)==5
assert max(y for t,x,y in posts)-min(y for t,x,y in posts)==6
print("PASS C3²/C5²/C4² and one integral theta template for all p≥7")

