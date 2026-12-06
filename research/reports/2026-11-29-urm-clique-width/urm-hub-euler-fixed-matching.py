"""Independent tiny symbolic signed-hub DP, with the matching fixed."""
from collections import defaultdict, Counter
from functools import lru_cache
from importlib import import_module
from itertools import product
from random import Random
from sys import argv
K=import_module('hub-compressed-forest-reference')
H=import_module('urm-rank-hub-sparsifier-audit')

@lru_cache(None)
def merge(a,b,c):
    if a==b==c==0:return (((),(),()),)
    ans=[]
    for step in product(range(2),repeat=3):
        if not any(step) or any(x>y for x,y in zip(step,(a,b,c))):continue
        for rest in merge(a-step[0],b-step[1],c-step[2]):
            ans.append(tuple(((0,) if u else ())+tuple(w+1 for w in seq)
                       for u,seq in zip(step,rest)))
    return tuple(ans)

@lru_cache(None)
def order_types(n):
    if n==0:return ((),)
    return tuple(r for h in range(1,n+1) for r in product(range(h),repeat=n)
                 if set(r)==set(range(h)))

def remap(obj,pin):
    d,q,p,F=obj
    return ({c:pin[x] for c,x in d},
            {c:pin[x] for c,x in q},
            {c:pin[x] for c,x in p},
            [(u,v,(pin[r],s,k)) for u,v,(r,s,k) in F])

def normalize(d,q,p,F):
    seen=sorted(set(d.values())|set(q.values())|set(p.values())|{e[2][0] for e in F})
    ren={x:i for i,x in enumerate(seen)}
    f=lambda z:tuple(sorted((a,ren[b]) for a,b in z.items()))
    return (f(d),f(q),f(p),tuple((u,v,(ren[r],s,k)) for u,v,(r,s,k) in F)),len(seen)

def nr(state):
    d,q,p,F=state
    return 1+max([-1]+[r for a,r in d+q+p]+[r for x,y,(r,s,k) in F])

def solve(root,M,N,k,log):
    mate={x:y for u,v in M for x,y in ((u,v),(v,u))}
    # Algebraic projection lines are independent of guessing which external
    # pins are finite. With fixed M, determine that finite status literally.
    info=H.tables(root,M,{x:0 for x in mate})
    if info is None:return 0
    hubs=lambda x,c:N+k*x.id+c
    GSIZE=N+k*(2*N+1)
    def visit(t):
        P,Q,X,_=info[t.id]
        ext=sorted(c for c,v in X.items() if v>=0)
        if t.left is None:
            if not P:return {((),(),(),()):1}
            i,=P
            assert len(ext)<=1
            return {normalize({i:r[0]}, {}, dict(zip(ext,r[1:])),[])[0]:1
                    for r in order_types(1+len(ext))}
        a,b=t.left,t.right
        pL,qL,_,_=info[a.id]
        pR,qR,_,_=info[b.id]
        DL,DR=visit(a),visit(b)
        sums=defaultdict(int)
        for ls,lweight in DL.items():
            for rs,rweight in DR.items():
                for ordP in order_types(len(ext)):
                    np=1+max(ordP,default=-1)
                    for L,R,Y in merge(nr(ls),nr(rs),np):
                        dL,ordL,eL,FL=remap(ls,L)
                        dR,ordR,eR,FR=remap(rs,R)
                        e={c:Y[o] for c,o in zip(ext,ordP)}
                        maxL={c:max(dL.get(c,-1),ordL.get(c,-1)) for c in pL.keys()|qL.keys()}
                        maxR={c:max(dR.get(c,-1),ordR.get(c,-1)) for c in pR.keys()|qR.keys()}
                        if any(eL.get(c,-1)!=max([e.get(t.relL[c],-1)]+[v for j,v in maxR.items() if (c,j) in t.cross])
                               for c in maxL):continue
                        if any(eR.get(c,-1)!=max([e.get(t.relR[c],-1)]+[v for j,v in maxL.items() if (j,c) in t.cross])
                               for c in maxR):continue
                        d = {c:(dL[t.left.base[v]] if v in t.left.base else dR[t.right.base[v]])
                             for c,v in P.items()}
                        q={}
                        def up(c,r):q[c]=max(q.get(c,-1),r)
                        for c,r in ordL.items():up(t.relL[c],r)
                        for c,r in ordR.items():up(t.relR[c],r)
                        clen=0
                        for i,j in t.cross:
                            if i in pL and j in pR and (pL[i],pR[j]) in M:
                                if dL[i]!=dR[j]:break
                                up(t.relL[i],dL[i]);up(t.relR[j],dR[j]);clen+=1
                        else:
                            assert set(q)==set(Q)
                            F=FL+FR
                            def add(u,v,r,bit=1):
                                if r>=0:
                                    F.append((min(u,v),max(u,v),(r,bit, t.id*GSIZE*GSIZE+len(F))))
                            def capr(n,p,c):return min(n.get(c,-1),p.get(c,-1))
                            cap={c:capr(q,e,c) for c in q}
                            for i,j in t.cross:
                                pl=pL.get(i); pr=pR.get(j)
                                ll=capr(ordL,eL,i);rr=capr(ordR,eR,j)
                                if pl is not None and pr is not None:
                                    add(pl,pr,min(dL[i],dR[j]),int((pl,pr) not in M))
                                if ll>=0 and rr>=0:add(hubs(a,i),hubs(b,j),min(ll,rr))
                                if ll>=0 and pr is not None:add(hubs(a,i),pr,min(ll,dR[j]))
                                if rr>=0 and pl is not None:add(pl,hubs(b,j),min(dL[i],rr))
                            for child,ar,aq,ae,ps,maps in [(a,dL,ordL,eL,pL,t.relL),(b,dR,ordR,eR,pR,t.relR)]:
                                for c,v in aq.items():
                                    add(hubs(child,c),hubs(t,maps[c]),min(capr(aq,ae,c),cap[maps[c]]))
                                for c,v in ps.items():
                                    if v not in P.values():
                                        add(v,hubs(t,maps[c]),min(ar[c],cap[maps[c]]))
                            B=set(P.values())|{hubs(t,c) for c,r in cap.items() if r>=0}
                            FF=K.compressed(GSIZE,F,B)
                            if FF is None:continue
                            state,num=normalize(d,q,e,FF)
                            # Every lost value class is an actual-variable class:
                            # pure external values can only occur on a finite e pin.
                            merged=set(L)|set(R)|set(Y)
                            lost=len(merged)-num
                            sums[state]+=lweight*rweight*(-1)**(clen+lost)
                            log['successful symbolic merges']+=1
        return {s:o for s,o in sums.items() if o}
    out=0
    for s,o in visit(root).items():
        assert not s[0] and not s[2] and not s[3]
        out+=o*(-1)**nr(s)
    return out

def run(full=False):
    rng=Random(1414);log=Counter()
    for n in range(1,7 if full else 6):
        for _ in range(24 if full else 8):
            k=rng.randrange(1,4)
            T=H.mk_parse(rng,n,k)
            for M in H.matchings(T.edges,n):
                V=sorted(v for e in M for v in e)
                idx={v:i for i,v in enumerate(V)}
                E=[(idx[u],idx[v]) for u,v in T.edges if u in idx and v in idx]
                want=int(K.matching_count(len(V),E)==1)
                got=solve(T,M,n,k,log)
                assert got==want,(T,M,got,want)
                log['fixed matching checks']+=1
            log['parses']+=1
    print(dict(log))

if __name__=='__main__':run('--full' in argv)
