"""Literal faithful-core permutation quotient catalogue (imprimitive degree16)."""
from collections import Counter
def mult3(x):return (0,2,3,1)[x] # primitive F4 scalar
def mul(x,y):return ((y if x&1 else 0) ^ (mult3(y) if x&2 else 0))
def transform(f,v):
    return sum(((f>>(2*(u^v)))&3)<<(2*u) for u in range(4))
def sig_f(f):
    return sum(mult3((f>>(2*u))&3)<<(2*mult3(u)) for u in range(4))
def mulG(a,b):
    f,u=a;g,v=b
    return f^transform(g,u),u^v
def invG(a):
    f,u=a
    return transform(f,u),u
def sigG(a):return sig_f(a[0]),mult3(a[1])
def group(X):
    G={(0,0)};Q=[(0,0)]
    for a in Q:
        for b in X:
            c=mulG(a,b)
            if c not in G:G.add(c);Q.append(c)
    return G
def key(G):
    def der(G):
        return group({mulG(mulG(invG(a),invG(b)),mulG(a,b)) for a in G for b in G})
    D=der(G)
    Z={a for a in G if all(mulG(a,b)==mulG(b,a) for b in G)}
    sq=Counter()
    for a in G:
        k=1;b=a
        while b!=(0,0):b=mulG(b,a);k+=1
        sq[k]+=1
    return len(G),len(D),len(Z),tuple(sorted(sq.items()))
out=Counter()
for U in [(0,),(0,1),(0,2),(0,3),(0,1,2,3)]:
    B={sum((mul(l,u)^b)<<(2*u) for u in range(4)) for l in U for b in range(4)}
    rep={x:min(x^b for b in B) for x in range(256)}
    R=sorted(set(rep.values()))
    direct=set()
    for f in R:
        g=rep[sig_f(f)] # lift of top 2 is sigma(lift of 1)
        c=rep[f^transform(g,1)]
        if rep[transform(f,1)^f] or rep[transform(g,2)^g]:continue
        if c!=rep[g^transform(f,2)] or c!=rep[sig_f(g)]:continue
        direct.add((0,f,g,c))
        G={(h^b,v) for v,h in enumerate((0,f,g,c)) for b in B}
        assert len(G)==4*len(B) and all(sigG(a) in G for a in G)
        A=group({mulG(invG(a),sigG(a)) for a in G})
        assert {mulG(invG(a),sigG(a)) for a in A} <= A
        fix=sum(sigG(a)==a for a in A)
        out[(len(U),key(G),key(A),fix)]+=1
    independently=set()
    sigperm=tuple(mult3(i) for i in range(4))
    for f in R:
        for g in R:
            row=(0,f,g,rep[f^transform(g,1)])
            if any(rep[sig_f(row[i])]!=row[sigperm[i]] for i in range(4)):continue
            if any(rep[row[i]^transform(row[j],i)]!=row[i^j] for i in range(4) for j in range(4)):continue
            independently.add(row)
    assert direct==independently,(U,direct,independently)
for k,v in sorted(out.items()):print(k,v)
c4,e4=[0]*3,[0]*3
for (z,_,A,fix),v in out.items():
    assert A[0]==A[2]==16 and A[1]==fix==1
    assert A[3] in (((1,1),(2,15)),((1,1),(2,3),(4,12)))
    (c4 if len(A[3])==3 else e4)[z.bit_length()-1]+=v
assert c4==[3,9,3] and e4==[1,3,1]
print("DUAL-GRAPH-CENSUS",c4,e4)
print("literal invariant subgroups",sum(out.values()))
