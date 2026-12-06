from itertools import product,permutations
from functools import cache
import sys
E=tuple((u,v)for v in range(12)for u in range(v))
Ix={e:i for i,e in enumerate(E)}
B=lambda u,v:1<<Ix[tuple(sorted((u,v)))]
def move(x):return x if x<4 else x^1
J=[B(move(u),move(v))for u,v in E]
Q=sum(1<<i for i,z in enumerate(J)if z==1<<i)
def bits(x):
    while x:
        b=x&-x;x^=b
        yield b.bit_length()-1
def action(z,X):return sum(X[i]for i in bits(z))
def emap(p):return [B(p[u],p[v])for u,v in E]
@cache
def pmask(U):
    if U==0:return (0,)
    u=(U&-U).bit_length()-1
    return tuple(B(u,v)|f for v in range(u+1,12)if U>>v&1 for f in pmask(U^(1<<u)^(1<<v)))
def pmoved(T):
    if not T:
        yield 0
        return
    a,*R=T
    for f in pmoved(R):yield f|B(a,a+1)
    for i,b in enumerate(R):
        for f in pmoved(R[:i]+R[i+1:]):
            yield f|B(a,b)|B(a+1,b+1)
            yield f|B(a,b+1)|B(a+1,b)
def allpacks():
    F=pmask(15);G=tuple(pmoved((4,6,8,10)))
    assert len(F)==3 and len(G)==len(set(G))==25
    O=set()
    for a,b,c in product(G,repeat=3):
        if (a&b)|(a&c)|(b&c):continue
        R=tuple(sorted((F[0]|a,F[1]|b,F[2]|c)))
        if (R[0]|R[1]|R[2])&Q==Q:O.add(R)
    assert len(O)==972
    return O
def matchmasks(L):
    out=[]
    for i in range(0,len(L),12):
        f=L[i:i+12];assert sorted(f)==list(range(12))
        out.append(sum(B(u,v)for u,v in zip(f[::2],f[1::2])))
    return sorted(out)
def normalizer():
    for p in permutations(range(4)):
     for q in permutations(range(4)):
      for s in product(range(2),repeat=3):
        yield emap(p+tuple(4+2*q[i]+(j^(s+(0,))[i])for i in range(4)for j in range(2)))
def run(packs_path,reps_path):
    region=allpacks()
    normals=list(normalizer())
    assert len({tuple(f)for f in normals})==4608
    selected=[]
    for row in open(packs_path):
        k,*r=map(int,row.split());assert len(r)==36 and k==len(selected)
        P=tuple(matchmasks(r));assert P in region
        C=[tuple(sorted(action(x,t)for x in P))for t in normals]
        orb=set(C)
        assert orb<=region
        region-=orb
        S=[t for t,p in zip(normals,C)if p==P]
        assert len(orb)*len(S)==4608
        F=P[0]|P[1]|P[2]
        selected.append((P,len(orb),S,F))
    assert not region and len(selected)==6
    cases=[[]for _ in selected]
    for row in open(reps_path):
        k,*r=map(int,row.split());assert len(r)==132
        F=matchmasks(r)
        P=tuple(z for z in F if action(z,J)==z)
        assert P==selected[k][0]
        R=tuple(z for z in F if action(z,J)!=z)
        assert len(R)==8 and len(set(R))==8 and set(R)=={action(x,J)for x in R}
        cases[k].append(R)
    M=pmask(4095);assert len(M)==10395
    for k,((P,sz,S,F),cand) in enumerate(zip(selected,cases)):
        A=sorted((z,action(z,J))for z in M if z<action(z,J) and not(z&action(z,J))
                 and not((z|action(z,J))&F))
        assert len(A)==768
        mp={m:i for i,V in enumerate(A)for m in V}
        T=[tuple(mp[action(x,f)]for x,_ in A)for f in S]
        assert len(set(T))==len(S)
        print(k,sz,len(S),len(A),len(cand),F>>64,F&((1<<64)-1))
        for x,y in A:
           q=x|y
           ep=[v for i,(u,v)in enumerate(E)if (q>>i&1) and u==1]
           assert len(ep)==2 and ep[0]//2==ep[1]//2 and min(ep)>=4
           print(ep[0]//2-2,q>>64,q&((1<<64)-1))
        for t in T:print(*t)
        for L in cand:
           ids=sorted({mp[x]for x in L})
           assert len(ids)==4
           print(*ids)
if __name__=='__main__':run(*sys.argv[1:3])
