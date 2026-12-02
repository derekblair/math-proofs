from collections import Counter
from itertools import combinations, product

def enough(d,m):return any(d+m<=w<=d+2*m for w in (8,16,32))
def build(q):
    n=8; graphs=[set() for _ in range(n)]
    def join(a,b):graphs[a].add(b);graphs[b].add(a)
    for v in range(4):join(v,4+v)
    arcs=[]
    for j in range(2):
        tmp=[]
        for i in range(4):
            length=q[i] if j==0 else 6-q[i]
            start=4*j+i; end=4*j+(i+1)%4
            seq=[start,*range(n,n+length-1),end]
            n+=length-1; graphs.extend(set() for _ in range(length-1))
            for a,b in zip(seq,seq[1:]):join(a,b)
            tmp.append(seq)
        arcs.append(tmp)
    F=[tuple(sorted(set(arcs[0][i]+arcs[1][i]))) for i in range(4)]
    assert all(len(a)==8 for a in F)
    return graphs,F

def cycles(G):
    out=set()
    for i in range(len(G)):
      def dfs(v,S,d,sec):
        if d>=3 and i in G[v] and v>sec:out.add((d,S))
        for w in G[v]:
          if w>i and not S>>w&1:dfs(w,S|1<<w,d+1,w if d==1 else sec)
      dfs(i,1<<i,1,-1)
    return sorted(out)

def rows():
 for q in product(range(1,6),repeat=4):
    if not (7<=sum(q)<=17):continue
    # Axis dihedral and top/bottom flip preserve the untyped test.
    orbits=[]
    for seq in (q,q[::-1],tuple(6-x for x in q),tuple(6-x for x in q[::-1])):
      orbits.extend(seq[i:]+seq[:i] for i in range(4))
    if q!=min(orbits):continue
    G,F=build(q);cs=cycles(G)
    yield q,G,F,cs

def collar_rows():
    bad=[];stats=Counter()
    for q,G,F,cs in rows():
      stats['shape']+=1
      F=[sum(1<<x for x in ff) for ff in F]
      for rg in product((0,1,2),repeat=4):
        R=sum(1<<i for i,c in enumerate(rg) if c==1)+sum(1<<(i+4) for i,c in enumerate(rg) if c==2)
        for typ in product((1,2),repeat=4):
          if any(typ[i]+typ[i-1]-bool(rg[i])<3 for i in range(4)):continue
          if any(typ[i]<(R&F[i]).bit_count() for i in range(4)):continue
          cols=[[Z for Z in (sum(1<<x for x in c) for c in (combinations([x for x in range(8,len(G)) if S>>x&1],m-(R&S).bit_count())))] for S,m in zip(F,typ)]
          for mx in product(*cols):
            M=R|sum(mx)
            stats['colors']+=1
            if not any(enough(d,(S&M).bit_count()) for d,S in cs):bad.append([q,typ,rg,M])
    assert stats['shape']==61 and stats['colors']==1329312 and len(bad)==1805
    print("Annuli: 61 parameter shapes, 1329312 masks, 1805 survivors")
    return bad

def paths(q):
    n=8; arcs=[]
    for j in range(2):
        tmp=[]
        for i in range(4):
            length=q[i] if j==0 else 6-q[i]
            s,e=4*j+i,4*j+(i+1)%4
            seq=[s,*range(n,n+length-1),e];n+=length-1
            tmp.append(seq)
        arcs.append(tmp)
    return arcs

def low_options(ty,e):
    if ty==2:return [0] if e==0 else ([1] if e==1 else [])
    return [0,1,2,3] if e==0 else ([1] if e==1 else [])

def compatible(typ,arc,M):
    ts=[[sum(M>>x&1 for x in (a,b)) for a,b in zip(s,s[1:])] for s in arc]
    options=[]
    for i in range(4):
      O=[]
      for w in product(*(low_options(typ[i],a) for a in ts[i])):
        if typ[i]==2 and w.count(0)>1:continue
        if any(a==b==0 for a,b in zip(w,w[1:])):continue
        O.append(w)
      options.append(O)
    for W in product(*options):
      ok=True
      for i in range(4):
        j=(i-1)%4
        if W[j][-1]!=W[i][0]:ok=False;break
        if W[i][0]==1 and ts[j][-1]==ts[i][0]==1 and not (M>>arc[i][0]&1):
            ok=False;break
      if ok:yield W


def with_low_flanks(old):
    bad=[]
    for q,typ,rg,M in old:
     for j,arc in enumerate(paths(q)):
      for W in compatible(typ,arc,M):
       bad.append([q,typ,rg,M,j,W])
    assert len(bad)==876
    print("Compatible low flank assignments: 876")
    return bad

def first_strap(old):
    bad=[]
    for q,t,rg,M,j,W in old:
     if j==0 and q[:2]==(1,1):
      assert W[0]==W[1]==(0,) and W[3][-1]==W[2][0]==0
      G,F=build(q);A=paths(q)[0];u=A[3][-2];v=A[2][1]
      assert not (M>>u&1 or M>>v&1) and v not in G[u]
      G[u].add(v);G[v].add(u)
      if any(enough(d,(S&M).bit_count()) for d,S in cycles(G)):continue
     bad.append([q,t,rg,M,j,W])
    assert len(bad)==492
    print("One forced P0 edge: 492 survivors")
    return bad

def second_strap(old):
    bad=[]
    for q,t,rg,M,j,W in old:
     if j==0 and q[:2]==(1,1):
      assert q==(1,1,3,3) and W[0]==W[1]==(0,)
      if W[2][1]!=W[3][-2]:continue
      G,F=build(q); A=paths(q)[0]
      straps=[(A[3][-2],A[2][1]),(A[3][1],A[2][-2])]
      for u,v in straps:
       assert v not in G[u]
       G[u].add(v);G[v].add(u)
      if any(enough(d,(S&M).bit_count()) for d,S in cycles(G)):continue
     bad.append([q,t,rg,M,j,W])
    assert len(bad)==108
    print("Both forced edges: 108 survivors")
    return bad

def edges(ar):return [list(zip(A,A[1:])) for A in ar]
def glue(G,paths,mark):
    G=[set(z) for z in G]
    for u,v,d in paths:
      if u==v:return False
      seq=[u,*range(len(G),len(G)+d-1),v];G.extend(set() for _ in range(d-1))
      for x,y in zip(seq,seq[1:]):
        if y in G[x]:return False
        G[x].add(y);G[y].add(x)
    return any(enough(d,(S&mark).bit_count()) for d,S in cycles(G))

def extensions(e,ne):
    if ne is None:yield [(e[0],e[1],4)];return
    cm=set(e)&set(ne)
    if len(cm)==1:yield [(*sorted(set(e)^set(ne)),3)];return
    assert len(cm)==0
    for a,b in (ne,ne[::-1]):
       for z in (1,2):yield [(e[0],a,z),(e[1],b,3-z)]

def with_p1(old):
    bad=[]
    for q,t,rg,M,j,W in old:
     assert q==(2,2,2,3) and j==1 and t.count(1)==1
     G,F=build(q); E=edges(paths(q)[j]); o=t.index(1)
     should=False
     for i in range(4):
      if t[i]!=2:continue
      for h,e in enumerate(E[i]):
       if W[i][h]!=1:continue
       marks=[x for x in e if M>>x&1]
       assert len(marks)==1
       if marks[0]<8:continue
       forced=[k for k,f in enumerate(E[o]) if set(e)&set(f)]
       if forced:
        assert len(forced)==1 and W[o][forced[0]]==1
        opts=[E[o][forced[0]]]
       else:
        opts=[None]+[f for k,f in enumerate(E[o]) if W[o][k]==1 and all(not(M>>x&1) for x in f)]
       if all(glue(G,p,M) for z in opts for p in extensions(e,z)):
        should=True;break
      if should:break
     if not should:bad.append([q,t,rg,M,j,W])
    assert len(bad)==0
    print("One P1 detour completion: 0 survivors")
    return bad


if __name__=='__main__':
    with_p1(second_strap(first_strap(with_low_flanks(collar_rows()))))
