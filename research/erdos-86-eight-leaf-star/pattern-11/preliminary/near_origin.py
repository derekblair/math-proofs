from itertools import combinations,permutations
from bridges import pressure
D=(4,8,16,32,64,128)
E=tuple(sorted(a^b for a,b in combinations(D,2)))
grp=[(0,1,*p,6,7) for p in permutations(range(2,6))]
def nm(x,p):
 return sum(1<<p[j] for j in range(8) if x>>j&1)

def cases(pattern):
 assert pattern in (10,11)
 deg_ok={d:{0,2,4} for d in D}
 if pattern==10:
    deg_ok[64]={0}
    deg_ok[128]={0,2}
 else:
    deg_ok[64]={1,3,5}
    deg_ok[128]={1,3}
 seen=set();R=[]
 for k in range(len(E)+1):
  for T in combinations(E,k):
   if T in seen:continue
   if any(sum(bool(x&d) for x in T) not in deg_ok[d] for d in D):continue
   if pressure(T)>8:continue
   Orb={tuple(sorted(nm(x,p) for x in T)) for p in grp}
   v=min(Orb)
   seen|=Orb
   R.append((v,pressure(v)))
 return E,R

if __name__=='__main__':
 for a in (10,11):
  for j,(R,s) in enumerate(cases(a)[1]):print(a,j,s,*R)

def extensions(pattern,i):
    v,p=cases(pattern)[1][i]
    assert p==8
    base=set(v)
    R=[x for x in range(256) if x.bit_count()%2==0 and x.bit_count()>=4 and pressure(base|{x})<=8]
    ok=[sum(1<<j for j,y in enumerate(R) if (x^y).bit_count()>=4) for x in R]
    def enum(U,k,Z):
        if k==0:
            yield tuple(sorted(base|set(Z)));return
        while U.bit_count()>=k:
            w=U&-U;U^=w;j=w.bit_length()-1
            yield from enum(U&ok[j],k-1,(*Z,R[j]))
    return list(enum((1<<len(R))-1,13-len(base),()))

def extensions_six(pattern,i):
    V,p=cases(pattern)[1][i]
    assert p==6
    base=set(V)
    L=[x for x in range(256) if x.bit_count()%2==0 and x.bit_count()>=4]
    out=set()
    by=[x for x in L if pressure(base|{x})==6]
    def emit(fixed,R,k):
        OK=[sum(1<<j for j,y in enumerate(R) if (x^y).bit_count()>=4) for x in R]
        def en(U,n,Z):
            if n==0:
                out.add(tuple(sorted(fixed|set(Z))));return
            while U.bit_count()>=n:
                w=U&-U;U^=w;j=w.bit_length()-1
                en(U&OK[j],n-1,(*Z,R[j]))
        en((1<<len(R))-1,k,())
    for z in L:
        if pressure(base|{z})==8:
            fixed=base|{z}
            R=[t for t in L if t!=z and pressure(fixed|{t})==8]
            emit(fixed,R,13-len(fixed))
    for a,b in combinations(by,2):
        if (a^b).bit_count()!=2:continue
        fixed=base|{a,b}
        assert pressure(fixed)==8
        R=[x for x in by if (x^a).bit_count()>=4 and (x^b).bit_count()>=4]
        emit(fixed,R,13-len(fixed))
    return sorted(out)

def quotient(pattern,i,S):
    v,_=cases(pattern)[1][i]
    g=[{x:nm(x,p) for x in range(256)} for p in grp if tuple(sorted(nm(x,p) for x in v))==v]
    sets=set(S);se=set();out=[]
    for Z in sorted(sets):
        if Z in se:continue
        orb={tuple(sorted(p[x] for x in Z)) for p in g}
        assert orb<=sets
        se|=orb
        out.append(Z)
    assert se==sets
    return out

def ext_small_gap(pattern,i):
    V,p=cases(pattern)[1][i]
    assert p in (4,6,8)
    L=[x for x in range(256) if x.bit_count()%2==0 and x.bit_count()>=4]
    dist={x:{y for y in L if (x^y).bit_count()==2} for x in L}
    index={x:j for j,x in enumerate(L)}
    OK=[sum(1<<j for j,y in enumerate(L) if x!=y and y not in dist[x]) for x in L]
    sets=set()
    done=set()
    def clique(fixed,R,k):
        def en(U,n,Z):
            if n==0:
                sets.add(tuple(sorted(fixed|set(Z))));return
            while U.bit_count()>=n:
                w=U&-U;U^=w;j=w.bit_length()-1
                en(U&OK[j],n-1,(*Z,L[j]))
        en(sum(1<<index[x] for x in R),k,())
    def visit(fixed,r):
        key=tuple(sorted(fixed))
        if key in done:return
        done.add(key)
        by=[]
        for x in L:
            if x in fixed:continue
            a=pressure(fixed|{x})
            if a==r:by.append(x)
            elif a<=8:visit(fixed|{x},a)
        if r==8:
            clique(fixed,by,13-len(fixed));return
        if r==6:
            sizes=(2,)
        else:
            assert r==4
            sizes=(3,4)
        bb=set(by)
        edges=[(x,y) for x in by for y in bb&dist[x] if y>x]
        clusters=edges if r==6 else sorted({tuple(sorted(set(e)|set(f))) for e,f in combinations(edges,2)})
        for z in clusters:
            Z=set(z)
            Q=Z.union(*(dist[t] for t in Z))
            rem=bb-Q
            need=13-len(fixed)-len(Z)
            if len(rem)<need or pressure(z)!=8-r:continue
            clique(fixed|Z,rem,need)
    visit(set(V),p)
    return sorted(sets)
