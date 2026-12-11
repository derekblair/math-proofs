# Brute-force audit of every inequality used in NEW-1 on many explicit instances (exact arithmetic).
import random, itertools, math, sys
from fractions import Fraction as Fr
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def close(G,e,f):
    (a,b),(c,d)=e,f
    if len({a,b,c,d})<4: return True
    return any(y in G[x] for x in (a,b) for y in (c,d))
def audit(G,H,col):
    # G: dict v->set ; H: list of edges (x,y) with col[x]!=col[y]; restrict host to V(H) as in KMP
    VH=set(x for e in H for x in e); Gr={x:G[x]&VH for x in VH}
    deg={x:len(Gr[x]) for x in VH}
    Hn={x:set() for x in VH}
    for x,y in H: Hn[x].add(y); Hn[y].add(x)
    sig=max(deg[x]+deg[y] for x,y in H); D=max(len(Hn[x]) for x in VH)
    out=[]
    for v in [x for x in VH if len(Hn[x])==D]:
        X=col[v]
        A=Hn[v]; C=Gr[v]-A; B=VH-Gr[v]-{v}
        F=[(x,y) for x,y in H if x in B and y in B]; E=len(F)
        BX={x for x in B if col[x]==X}; BY=B-BX
        Fn={x:set() for x in B}
        for x,y in F: Fn[x].add(y); Fn[y].add(x)
        DF=max([len(Fn[x]) for x in B]+[0])
        h={x:len(Hn[x]&A) for x in BX}; f={x:len(Fn[x]) for x in B}
        Pi=sum(len(Gr[y]&A) for y in BY)+sum(len((Gr[x]&A)-Hn[x]) for x in BX)
        hsum=sum(h.values())
        SA=sum(deg[a] for a in A)
        # checks
        assert v not in A
        assert SA<=D*(sig-deg[v])                                # budget
        assert hsum+Pi+D<=SA, ('distinct',hsum,Pi,D,SA)          # NEW-1 distinctness
        assert hsum+Pi+D<=D*(sig-D)                              # (5)
        assert len(H)<=D*(sig-D)-Pi+E                            # (1)
        if E>0:
            S=Fr(sum(h[x]*f[x] for x in BX),D)
            assert D*E<=DF*Pi+sum(h[x]*f[x] for x in BX)          # step 1
            k=Fr(D,DF)
            assert Pi>=k*(E-S)                                   # (2)
            assert S<=Fr(hsum*E,hsum+E)                          # AM-GM with total h
            assert Pi*(hsum+E)>=k*E*E                            # combined
            Acal=D*(sig-D); w=Acal+E-Pi
            assert w>=len(H)
            q=w*w-(Acal+E)*w+k*E*E
            assert q<=0, ('quadratic',q)
            disc=(Acal+E)**2-4*k*E*E
            assert disc>=0
            wp=((Acal+E)+math.sqrt(disc))/2
            assert len(H)<=wp+1e-9 and len(H)<=Acal+E-float(k*E*E/(D*D+E))+1e-9
            out.append((len(H)/sig**2, float(len(H)/wp), E))
    return out
def rand_instance(n,p):
    G={i:set() for i in range(n)}
    for i,j in itertools.combinations(range(n),2):
        if random.random()<p: G[i].add(j); G[j].add(i)
    col={i:random.randint(0,1) for i in range(n)}
    cand=[(i,j) for i in range(n) for j in G[i] if i<j and col[i]!=col[j]]
    random.shuffle(cand); H=[]
    for e in cand:
        if all(close(G,e,f) for f in H): H.append(e)
    return G,H,col
def blowup_C5(t, extra=0.0):
    # C5 blow-up, parts of size t; H = edges between parts (0,1),(1,2),(2,3)... choose bipartite sub-family
    n=5*t; part=lambda x:x//t
    G={i:set() for i in range(n)}
    for i,j in itertools.combinations(range(n),2):
        if (part(i)-part(j))%5 in (1,4) or random.random()<extra: G[i].add(j); G[j].add(i)
    col={i:(0 if part(i) in (0,2) else 1) for i in range(n)}
    cand=[(i,j) for i in range(n) for j in G[i] if i<j and col[i]!=col[j]]
    random.shuffle(cand); H=[]
    for e in cand:
        if all(close(G,e,f) for f in H): H.append(e)
    return G,H,col
cnt=0; worst=0; worstw=0
for it in range(int(sys.argv[2]) if len(sys.argv)>2 else 3000):
    r=random.random()
    if r<0.6: G,H,col=rand_instance(random.randint(4,24),random.uniform(0.1,0.9))
    else: G,H,col=blowup_C5(random.randint(1,6),random.uniform(0,0.3))
    if len(H)<1: continue
    for a,b,E in audit(G,H,col):
        cnt+=1; worst=max(worst,a); worstw=max(worstw,b); cntE=globals().get('cntE',0)+(E>0); globals()['cntE']=cntE
print('instances(v-choices) audited',cnt,'with E(F)>0:',globals().get('cntE',0),'max |E|/sigma^2',worst,'max |E|/w+',worstw,'NO VIOLATION')
