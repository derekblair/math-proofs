from itertools import combinations
def edges(cyc):
    return {tuple(sorted((v,cyc[(i+1)%len(cyc)]))) for i,v in enumerate(cyc)}

def cycle(G,k):
    def go(path):
        if len(path)==k:return tuple(path) if path[0] in G[path[-1]] else None
        for u in sorted(G[path[-1]]):
            if u>path[0] and u not in path:
                z=go(path+[u])
                if z:return z
        return None
    for r in range(len(G)):
        z=go([r])
        if z:return z
    return None
# 7-face disk obstruction uses I+5x=2(m−7); x=0 disconnects I>0,
# and within I internal vertices either forest or planar girth>=7.
assert [(i,x) for x in range(4) for i in range(19) if i+5*x==2]==[(2,0)]
v=[(i,x) for x in range(1,4) for i in range(19) if i+5*x==18]
assert v==[(13,1),(8,2),(3,3)]
assert all(3*i-x>2*(i-1) and 5*(3*i-x)>14*(i-2) for i,x in v)
assert 1+7*sum(6**r for r in range(4))==1814
print("heptagonal disk and distance arithmetic passed")

def klein_map():
    q=7
    def can(a):return min(tuple(x%q for x in a),tuple(-x%q for x in a))
    def prod(a,b):
        x,y,z,w=a;k,l,m,n=b
        return can((x*k+y*m,x*l+y*n,z*k+w*m,z*l+w*n))
    A=can((0,-1,1,0)); B=can((0,-1,1,1)); e=can((1,0,0,1))
    G=[e]; S={e}
    for g in G:
        for x in (A,B):
            h=prod(g,x)
            if h not in S:S.add(h);G.append(h)
    assert len(G)==168
    index={g:i for i,g in enumerate(G)}
    def perm(x):return [index[prod(g,x)] for g in G]
    a=perm(A);b=perm(B)
    # End boundary step: traverse edge and take a fixed cyclic turn.
    f=[b[a[i]] for i in range(168)]
    def partition(p,k):
        seen=set();C=[];V={}
        for r in range(168):
            if r in seen:continue
            s=[];i=r
            while i not in seen:seen.add(i);V[i]=len(C);s.append(i);i=p[i]
            assert i==r and len(s)==k
            C.append(s)
        return C,V
    V,v=partition(b,3);F,fid=partition(f,7)
    gr=[set() for r in V]
    for i in range(168):
        r,s=v[i],v[a[i]]
        assert r!=s and s not in gr[r]
        gr[r].add(s)
    assert all(len(w)==3 for w in gr)
    faces=[[v[i] for i in r] for r in F]
    assert all(len(set(r))==7 for r in faces)
    for U,W in combinations(faces,2):
        common=set(U)&set(W)
        assert len(common)<=2
        if len(common)==2:
            x=tuple(sorted(common));assert x in edges(U) and x in edges(W)
    d=[set() for i in F]
    for i in range(168):
        r,s=fid[i],fid[a[i]]
        assert r!=s and s not in d[r]
        d[r].add(s)
    expected={tuple(sorted(fid[x] for x in t)) for t in V}
    assert len(expected)==56 and all(len(set(t))==3 for t in expected)
    actual={tuple(sorted((i,j,k))) for i in range(len(d)) for j in d[i] for k in d[i]&d[j]}
    assert actual==expected
    assert all(cycle(gr,k) is None for k in (3,4,5,6)) and cycle(gr,7)
    print("Klein signed-free seed",len(gr),84,len(faces),"primal short",
          {k:bool(cycle(gr,k)) for k in (4,5,6,7,8,16)},
          "dual triangles",sum(len(d[i]&d[j]) for i in range(len(d)) for j in d[i])//6)
klein_map()
