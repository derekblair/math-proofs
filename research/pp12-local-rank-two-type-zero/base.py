from itertools import combinations
import sys
V=tuple(range(12))
E=tuple(combinations(V,2))
I={e:i for i,e in enumerate(E)}

def pairings(xs):
    if not xs:
        yield ()
        return
    x,*ys=xs
    for i,y in enumerate(ys):
        for M in pairings(ys[:i]+ys[i+1:]):
            yield ((x,y),)+M

def action(parts):
    assert sum(parts)==12
    p=[]
    for i in parts:
        n=len(p)
        p.extend(list(range(n+1,n+i))+[n])
    return tuple(p)

def transform(M,p):
    return tuple(sorted(tuple(sorted((p[u],p[v])))for u,v in M))

def edge_orbits(p):
    orbit={}
    idx=0
    for e in E:
        if e in orbit:continue
        z=e
        while z not in orbit:
            orbit[z]=idx
            z=tuple(sorted(p[u]for u in z))
        assert z==e
        idx+=1
    return orbit,idx

def admissible(p):
    em,n=edge_orbits(p)
    eligible=[];seen=set()
    for M in pairings(V):
        if M in seen:continue
        N=M;O=[]
        while not O or N!=M:
            O.append(N);seen.add(N)
            N=transform(N,p)
        flat=[e for A in O for e in A]
        if len(flat)==len(set(flat)):
            key=sum(1<<i for i in {em[x]for x in flat})
            eligible.append((key,tuple(O)))
    assert len(seen)==10395
    return n,eligible

def run(parts):
    p=action(parts)
    n,eligible=admissible(p)
    byedge=[[k for k,(m,_) in enumerate(eligible)if m>>i&1]for i in range(n)]
    count=0
    def dfs(left,pack):
        nonlocal count
        if not left:
            M=tuple(sorted(A for k in pack for A in eligible[k][1]))
            assert sorted(e for A in M for e in A)==list(E)
            count+=1
            if count>2000:raise RuntimeError('scope cap hit')
            yield M
            return
        choices=None
        for i in range(n):
            if not left>>i&1:continue
            opts=[k for k in byedge[i] if eligible[k][0]&left==eligible[k][0]]
            if not opts:return
            if choices is None or len(opts)<len(choices):choices=opts
        for k in choices:yield from dfs(left^eligible[k][0],pack+[k])
    out=list(dfs((1<<n)-1,[]))
    assert len(set(out))==len(out)
    print(parts,n,len(eligible),count,file=sys.stderr)
    return sorted(out)

if __name__=='__main__':
    for c,parts in enumerate(((8,4),(8,2,2),(8,2,1,1),(8,1,1,1,1))):
        for M in run(parts):
            print(c,*(x for C in M for e in C for x in e))
