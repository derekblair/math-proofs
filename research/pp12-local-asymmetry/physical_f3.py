"""Exact physical orbit representatives for four moved colour pairs on K12."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from support_census import E,V,edge,MOVES,PERMS,components,rows
from skeleton_census import run,PM,ALL,TOK
import argparse

K12=tuple(combinations(range(12),2))
I={e:i for i,e in enumerate(E)}
G_CUT=[sum(e for (u,v),e in edge.items()if j in (u,v))for j in V]

def flip(M):
    return tuple(sorted(tuple(sorted((u^1,v^1)))for u,v in M))

def physical(p,M):
    return tuple(sorted(tuple(sorted((2*p[u//2]+u%2,2*p[v//2]+v%2)))for u,v in M))

def support(M):
    return sum(edge[e]for e in {(u//2,v//2)for u,v in M})

@lru_cache(None)
def cycles(m):
    adj={v:[] for v in V}
    for j,(a,b)in enumerate(E):
        if m>>j&1:adj[a].append(b);adj[b].append(a)
    assert all(len(a)==2 for a in adj.values())
    unseen=set(V); out=[]
    while unseen:
        v=min(unseen); path=[v]
        while (n:=set(adj[path[-1]])-set(path)):
            path.append(min(n))
        assert v in adj[path[-1]]
        out.append(tuple(path));unseen-=set(path)
    assert len(out) in (1,2)
    return tuple(out)

@lru_cache(None)
def setup(t):
    assert tuple(sorted(t))==t and not any(a&b&c for a,b,c in combinations(t,3))
    cy=tuple(cycles(m)for m in t)
    ph=tuple(i for i,cs in enumerate(cy)if len(cs)==2)
    phix={j:15+l for l,j in enumerate(ph)}
    complement=[]; used=0
    for m in t:
        complement.append(used&m);used|=m
    edges=tuple(tuple((u,v)for C in cs for u,v in zip(C,C[1:]+C[:1]))for cs in cy)
    same=[m for m,n in Counter(t).items()if n==2]
    assert len(same)<=2 and all(len(cycles(m))==1 for m in same)
    stab=[j for j,s in enumerate(zip(*(MOVES[m]for m in t)))if tuple(sorted(s))==t]
    cover=tuple(tuple(j for j,m in enumerate(t)if m>>k&1)for k in range(15))
    succ=tuple(dict(es)for es in edges)
    phase_cuts=G_CUT.copy()
    for j in ph:
        for C in cy[j]:phase_cuts[C[0]]|=1<<phix[j]
    return cy,ph,phix,complement,used,edges,same,stab,cover,succ,phase_cuts

@lru_cache(None)
def seed_words(t,root):
    cy,ph,phix,complement,used,edges,same,stab,cover,succ,phase_cuts=setup(t)
    star=sum(edge[tuple(sorted((root,v)))] for v in V if v!=root)
    equations=[(j,C)for j,m in enumerate(t)for C in components(m)]
    z0=[z for z in range(1<<15) if not z&star and all(
        ((z^complement[j])&C).bit_count()%2==C.bit_count()%2 for j,C in equations)]
    return tuple(z|(f<<15)for f in range(1<<len(ph))for z in z0)

@lru_cache(None)
def acts(t,j):
    p=PERMS[j]
    im=tuple(I[tuple(sorted((p[u],p[v])))]for u,v in E)
    inv=tuple(p.index(v)for v in V)
    slots=[]; seen=set()
    for m in t:
        m0=MOVES[m][j]
        k=next(k for k,x in enumerate(t)if k not in seen and x==m0)
        slots.append(k);seen.add(k)
    inverse=tuple(slots.index(k)for k in range(len(t)))
    return p,im,inv,tuple(slots),inverse

def engine(t,S,root):
    cy,ph,phix,complement,used,edges,same,stab,cover,succ,phase_cuts=setup(t)
    star=[(I[tuple(sorted((root,v)))],phase_cuts[v])for v in V if v!=root]
    def gauge(z):
        for i,c in star:
            if z>>i&1:z^=c
        return z
    dup=[w>>6 for w,n in Counter(S).items()if n==2]
    assert all(C and not C&used for C in dup)
    assert all(not a&b for i,a in enumerate(dup)for b in dup[:i])
    span=[0]
    for C in same+dup:span+=[z^C for z in span]
    mods={gauge(z)for z in span}
    kernel=len(span)//len(mods)
    assert kernel in (1,2,4,8)
    def canon(z):
        z=gauge(z)
        return min(z^d for d in mods)
    D={canon(z)for z in seed_words(t,root)}
    assert len(D)*len(mods)==len(seed_words(t,root))
    O=tuple(tuple(j for j,w in enumerate(S)if w>>(6+i)&1)for i in range(15))
    assert all(len(O[i])+len(cover[i])==2 for i in range(15))
    H=tuple(j for j in stab if tuple(sorted(PM[w][j]for w in S))==S)

    def endpoint_bits(z,j):
        out=[-1]*6
        Z=z^complement[j]
        for k,C in enumerate(cy[j]):
            out[C[0]]=(z>>phix[j]&1) if k else 0
            for u,v in zip(C,C[1:]):out[v]=out[u]^(Z>>I[tuple(sorted((u,v)))]&1)^1
        return out

    def expand(z):
        F=[]
        for j in range(len(t)):
            T=endpoint_bits(z,j)
            M=tuple(sorted(tuple(sorted((2*u+T[u],2*v+(1^T[v]))))for u,v in edges[j]))
            F.extend((M,flip(M)))
        for j,w in enumerate(S):
            M=[(2*u,2*u+1)for u in TOK[w]if u<6]
            for i in TOK[w]:
                if i<6:continue
                k=i-6;u,v=E[k]
                a=(z>>k&1)^int(bool(cover[k]) or O[k][0]!=j)
                M.extend(((2*u,2*v+a),(2*u+1,2*v+(a^1))))
            F.append(tuple(sorted(M)))
        assert sorted(e for M in F for e in M)==K12_as_list
        return tuple(sorted(F))

    def extract(F):
        fixed=[]; groups=defaultdict(list); seen=set()
        for M in F:
            N=flip(M)
            if M==N:fixed.append(M)
            elif M not in seen:
                groups[support(M)].append(min(M,N));seen|={M,N}
        assert len(fixed)==3 and len(seen)==8 and seen<=set(F)
        assert Counter({m:len(a)for m,a in groups.items()})==Counter(t)
        groups={k:sorted(a,reverse=True)for k,a in groups.items()}
        Z=0; seenmask=0
        for j,m in enumerate(t):
            out={}
            for a,b in groups[m].pop():
                u,v=a//2,b//2;k=I[u,v]
                if not seenmask>>k&1:Z|=((a^b)&1)<<k
                else: assert ((Z>>k&1)^((a^b)&1))==1
                if succ[j][u]==v:out[u]=a&1
                else:
                    assert succ[j][v]==u
                    out[v]=b&1
            assert len(out)==6
            if j in phix:
                u,v=[C[0]for C in cy[j]]
                Z|=(out[u]^out[v])<<phix[j]
            seenmask|=m
        W=defaultdict(list)
        for M in fixed:
            loop=0; q=0; z=0
            for a,b in M:
                u,v=a//2,b//2
                if u==v:loop|=1<<u
                else:
                    i=I[u,v];q|=1<<i;z|=((a^b)&1)<<i
            W[loop|(q<<6)].append(z)
        assert tuple(sorted(w for w,rs in W.items()for r in rs))==S
        for w in S:
            for k in TOK[w]:
                if k>=6 and not seenmask>>(k-6)&1:
                    seenmask|=1<<(k-6);Z|=W[w][0]&(1<<(k-6))
        assert seenmask==(1<<15)-1
        return canon(Z)

    def abstract(z,j):
        p,im,inv,slot,back=acts(t,j)
        w=0
        for i,k in enumerate(im):
            b=z>>i&1
            if len(cover[i])==2 and slot[cover[i][0]]!=cover[k][0]:b^=1
            if not cover[i] and PM[S[O[i][0]]][j]!=S[O[k][0]]:b^=1
            w|=b<<k
        for j in ph:
            i=back[j]
            T=endpoint_bits(z,i)
            f=0
            for C in cy[j]:
                v=C[0];u=inv[v]
                f^=T[u]^int(p[succ[i][u]]!=succ[j][v])
            w|=f<<phix[j]
        return canon(w)
    return D,H,kernel,expand,extract,abstract

K12_as_list=list(K12)
def orbit_scan(t,S,alt):
    D,H,kernel,expand,extract,abstract=engine(t,S,2 if alt else 0)
    hist=Counter()
    free={}
    mapchecks=0
    while D:
        z=min(D)
        F=expand(z)
        assert extract(F)==z
        lookup={}
        for k in H:
            q=extract(tuple(physical(PERMS[k],M)for M in F)) if alt else abstract(z,k)
            if alt:
                assert q==abstract(z,k)
                mapchecks+=1
            lookup.setdefault(q,z)
        O=set(lookup)
        assert z in O and O<=D and len(H)%len(O)==0
        D-=O
        stab=len(H)//len(O)
        hist[kernel*stab]+=1
        if kernel*stab==1:free.update(lookup)
    return hist,free,expand,extract,mapchecks

class PhysicalStream:
    """Read the deterministic (support,skeleton)-sorted receipt one row ahead."""
    def __init__(self,file):
        self.f=open(file)
        self.advance()
    def advance(self):
        line=self.f.readline()
        if not line:
            self.current=None
        else:
            i,k,*u=map(int,line.split())
            assert len(u)==132
            self.current=((i,k),tuple(tuple(zip(u[j:j+12:2],u[j+1:j+12:2]))
                                   for j in range(0,132,12)))
    def on(self,key):
        assert self.current is None or self.current[0]>=key
        while self.current is not None and self.current[0]==key:
            v=self.current[1]
            self.advance()
            yield v
    def finish(self):
        assert self.current is None
        self.f.close()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--first',type=int,default=0)
    ap.add_argument('--last',type=int,default=len(rows))
    ap.add_argument('--alternate',nargs='?',const='-')
    ap.add_argument('--count-only',action='store_true')
    ap.add_argument('--support',type=int,action='append')
    o=ap.parse_args()
    alt=o.alternate is not None
    prev=PhysicalStream(o.alternate) if o.alternate and o.alternate!='-' else None
    grand=0; checks=0
    for i,(t,_,val) in enumerate(rows):
        if val[0]!='viable' or not o.first<=i<o.last or (o.support and i not in o.support):continue
        raw,skeletons=run(t)
        assert len(seed_words(t,0))==len(seed_words(t,2))==val[-1]
        by=Counter(); ns=0
        for k,(S,nh) in enumerate(skeletons):
            hist,free,expand,extract,n=orbit_scan(t,S,alt)
            checks+=n
            labelled=set(free.values());ngr=len(labelled)
            assert hist[1]==ngr
            if prev is not None:
                got=[free[extract(F)]for F in prev.on((i,k))]
                assert len(got)==len(set(got)) and set(got)==labelled
            if not alt and not o.count_only:
                for z in sorted(labelled):
                    print(i,k,*(v for M in expand(z)for e in M for v in e))
            by.update(hist);ns+=ngr
            print('skeleton',i,k,nh,ngr,dict(sorted(hist.items())),file=__import__('sys').stderr)
        print('support',i,*t,raw,len(skeletons),ns,dict(sorted(by.items())),file=__import__('sys').stderr,flush=True)
        grand+=ns
    if prev is not None:prev.finish()
    print('total',grand,'physical-action-checks',checks,file=__import__('sys').stderr)
if __name__=='__main__':main()
