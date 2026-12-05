"""Solver-free reconstruction of the signed star-exchange bound, standard library."""
from functools import cache
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
from fractions import Fraction
import sys,json
from d19_data import links,J as masks,payload,OLD_ROWS
J={r:{'S':S,'ambient_T':14,'core_T':14,'ambient_link':14,'deg':12}
    for r,S in masks.items()}

W={(0,2):2,(0,4):4,(1,4):4,(3,2):2,(3,3):4,(4,2):4,(5,2):1,(5,3):2}

def possible(n):
    return 4 if n>=9 else 3 if n>=6 else 2 if n>=3 else int(n>=1)
def old_independent(S,m):
    return max(i.bit_count() for i in range(512) if i&m==i
            and all(not(S[v]&i) for v in range(9) if i>>v&1))
def capfor(S):
    C={}
    for u,v in combinations(range(9),2):
        if S[u]>>v&1:continue
        a=S[u].bit_count();b=S[v].bit_count()
        m=old_independent(S,511&~(S[u]|S[v]|1<<u|1<<v))
        C[u,v]=max((s for s in range(13) if a+b+s+m+max(possible(14-a-b-s),
                    possible(7-a-s)+possible(7-b-s),
                    3 if s==1 and a<=4 and b<=4 else 0)<14),default=-1)
    return C
@cache
def rooted(d):
    P=set()
    for kind,E in enumerate(links):
        B=[0]*8
        for u,v in E:B[u]|=1<<v;B[v]|=1<<u
        for w in range(8):
            N=tuple(v for v in range(8) if B[w]>>v&1)
            if len(N)!=d:continue
            X=[v for v in range(8) if v!=w and not (B[w]>>v&1)]
            for Q in permutations(N):
                M=[sum(1<<j for j,u in enumerate(Q) if B[v]>>u&1) for v in X]
                P.add((kind,tuple(sorted(M))))
    return tuple(sorted(P))
def model(r,ds,z):
    S=J[r]['S'][:9];d=[x.bit_count() for x in S];sat=[u for u in range(9) if u not in ds or (u==z and ds.count(u)==1)]
    N=[tuple(v for v in range(9) if S[u]>>v&1) for u in range(9)]
    P={u:rooted(d[u]) for u in sat}
    T={(u,m) for u,R in P.items() for _,p in R for m in p}
    Z={}; V=[]
    def new(label):
        Z[label]=len(V);V.append(label);return len(V)-1
    E={(u,v):new(('D',u,v)) for u,v in combinations(range(12),2) if
             not(u<9 and v<9 and S[u]>>v&1)}
    def sig(u,H):return sum(1<<j for j,v in enumerate(N[u]) if v in H)
    U={}
    for n in range(3,5 if z==-1 else 4):
      for H in combinations(range(12),n):
        if all(u in sat for u in H) and not any(S[u]>>v&1 for u,v in combinations(H,2)):continue
        marks=tuple((u,sig(u,H)) for u in H if u in sat)
        if not all(p in T for p in marks):continue
        U[H]=new(('X',H))
    A={(u,k,mask):new(('M',u,k,mask)) for u,R in P.items() for k,mask in R}
    rows=[]; lo=[];hi=[]
    def add(Y,a,b=None):
        rows.append(Y);lo.append(a);hi.append(a if b is None else b)
    for u in range(9):
        add({j:1 for H,j in E.items() if u in H},3-ds.count(u))
        if u in sat:add({j:1 for (v,k,R),j in A.items() if u==v},1)
        else:add({j:1 for H,j in U.items() if u in H},7-d[u]+ds.count(u))
    for u in range(9,12):
        K={j:1 for H,j in E.items() if u in H}
        add(K,2,10) # no D0 or D1 ghost assumed in this scout
        add({**K,**{j:1 for H,j in U.items() if u in H}},10)
    add({j:1 for j in E.values()},19)
    # H=15 rules out s=0 (six doubles and at most two old
    # deficits, but only three complementary singletons), and
    # s=2 (the third ghost consumes one common-neighbor quota).
    add({E[i]:1 for i in combinations(range(9,12),2)},0,2)
    add({j:1 for j in U.values()},18)
    add({j:1 for H,j in U.items() if len(H)==4},int(z==-1))
    for u,m in sorted(T):
        Y={j:1 for H,j in U.items() if u in H and sig(u,H)==m}
        Y.update({j:-R.count(m) for (v,_,R),j in A.items() if v==u and m in R})
        add(Y,0)
    for H,cap in capfor(S).items():
        if H not in E:continue
        add({E[H]:1,**{j:1 for G,j in U.items() if set(H)<=set(G)}},0,cap)
    cuts=set()
    for i,j,k in combinations(range(12),3):
        a=[E.get(p) for p in ((i,j),(i,k),(j,k))]
        if None not in a:cuts.add((2,tuple(sorted(a))))
    for i,j in combinations(range(12),2):
        C=[v for v in range(12) if v not in (i,j) and all(tuple(sorted(p)) in E for p in ((i,v),(j,v)))]
        for X in combinations(C,3):
            a=tuple(sorted(E[tuple(sorted((u,v)))] for u in (i,j) for v in X))
            cuts.add((5,a))
    for b,X in sorted(cuts):add({i:1 for i in X},0,b)
    # Star Hall: exterior columns through a common owner u form a clean set
    # even when edges between them are unknown. Its support union cannot
    # have smaller size than the number of selected columns.
    for l in range(3,7):
       for H in combinations(range(12),l):
         for u in H:
           Q={E[tuple(sorted((u,w)))]:1 for w in H if w!=u and tuple(sorted((u,w))) in E}
           for m in range(3,min(4,l)+1):
             for Y in combinations([v for v in H if v!=u],m-1):
                T=tuple(sorted((u,*Y)))
                if T in U:Q[U[T]]=1
           if any(V[j][0]=='X' for j in Q):add(Q,0,l-1)
         # Three large supports inside four owners always share an owner,
         # so pairs are nonlone and no three can form a triangle.
         if l==4:
           B={U[q]:1 for m in (3,4) for q in combinations(H,m) if q in U}
           if B:
             add(B,0,4)
             # Every large support of U4 intersects every D pair
             # in U4, hence all D/A graph edges to these D columns
             # are forbidden by their lone incidences. The added D
             # star columns are mutually nonadjacent.
             for u in H:
                D={E[tuple(sorted((u,v)))]:1 for v in H if v!=u and tuple(sorted((u,v))) in E}
                if D:add({**B,**D},0,4)
    # Two equal true triples with a D-distance-two pair are forbidden:
    # those two old singleton markers also lie over the same three owners.
    for H,x in U.items():
      if len(H)!=3:continue
      for a,b in combinations(H,2):
        for q in range(12):
          if q in (a,b):continue
          y=E.get(tuple(sorted((a,q))));z0=E.get(tuple(sorted((b,q))))
          if y is not None and z0 is not None:add({x:1,y:17,z0:17},0,35)
    tri=(9,10,11)
    if len(ds)>=1 and tri in U:
        add({U[tri]:1},0,1)
    up=[18 if v[0]=='X' else 1 for v in V]
    return V,d,rows,lo,hi,up

def target():
    M=payload['middle']
    for r,L,k,_ in M:
        if k=='infeas' or k!='weak' and Fraction(k)>=4:continue
        S=OLD_ROWS[r]
        j=next(i for i,T in J.items() if tuple(T['S'][:9])==S and
             tuple(T[k] for k in ('ambient_T','core_T','ambient_link','deg'))==(14,14,14,12))
        D=tuple(u for u,w in enumerate(L) for _ in range(w))
        assert len(D)==len(set(D))==2
        yield j,D,9
def costD19(S,D,u,k,m):
    d=S[u].bit_count();a=sum(bool(S[u]>>v&1) for v in set(D))
    B={(0,4),(1,4),(3,3),(4,2)}
    F={(0,2),(1,3),(3,2),(4,3)}
    if (k,d) in B or a==0 and (k,d) in F:return 4
    if a==0 and k==5 and d==3 and sum(x.bit_count() for x in m)==5:return 2
    if a<=1:return {(0,2):2,(3,2):2,(5,3):2,(5,2):1}.get((k,d),0)
    return 0
def checked(r,j,z,entry):
    V,d,rows,lo,hi,up=model(r,j,z)
    kind,f,dct=entry; assert kind=='lower'
    c=[costD19(J[r]['S'][:9],j,v[1],v[2],v[3]) if v[0]=='M' else 0 for v in V]
    w=[Fraction(0)]*len(V); val=Fraction(0)
    assert set(dct)=={'eq','up','low','upper'}
    for k,E in dct.items():
     assert len({u for u,_ in E})==len(E)
     for i,a in E:
      y=Fraction(a)
      if k=='upper':
       assert 0<=i<len(V) and y<=0
       w[i]+=y;val+=up[i]*y
      else:
       assert 0<=i<len(rows)
       assert (k=='eq' and lo[i]==hi[i]) or (k!='eq' and lo[i]<hi[i] and y<=0)
       sign=-1 if k=='low' else 1
       val+=(lo[i] if k=='low' else hi[i])*y*sign
       for j,z in rows[i].items():w[j]+=sign*y*z
    assert all(a<=b for a,b in zip(w,c))
    assert val==Fraction(f)
    return val



if __name__=='__main__':
    Y={(r,tuple(j),z): e for r,j,z,e in payload['joint']}
    wanted=set(target());assert wanted==set(Y) and len(Y)==83
    out=[checked(r,D,z,e) for (r,D,z),e in sorted(Y.items())]
    assert min(out)==5 and all(v>=5 for v in out)
    print('D19 H13 independent exact star reconstruction',len(out),'minimum quarter weight',min(out))
