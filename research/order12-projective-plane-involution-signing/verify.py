from itertools import combinations
from collections import defaultdict
import json, sys

def gauss(rows,n,trace=False):
    E={}
    for i,(mask,b) in enumerate(rows):
        t=1<<i if trace else 0
        while mask:
            k=mask.bit_length()-1
            if k not in E:E[k]=(mask,b,t);break
            a,e,w=E[k];mask^=a;b^=e;t^=w
        else:
            if b:return None,len(E),t
    ans=0
    for k,(mask,b,_) in sorted(E.items()):
        if (mask&ans).bit_count()%2!=b:ans|=1<<k
    assert all((ans&r).bit_count()%2==b for r,b in rows)
    return ans,len(E),0

def make_support(A):
    n=len(A);g=n//2;Q=n*g
    rows=[set()for _ in range(Q)]
    for i in range(n):
        for j in range(n):
            assert sorted(A[i][j])==list(range(g))
            for x,y in enumerate(A[i][j]):rows[g*i+x].add(g*j+y)
    cols=[{r for r,s in enumerate(rows)if c in s}for c in range(Q)]
    for T in (rows,cols):
        assert all(len(s)==n for s in T)
        for i,j in combinations(range(Q),2):
            assert len(T[i]&T[j])==(0 if i//g==j//g else 2)
    return rows,cols

def literal(rows,cols):
    E={(r,c):i for i,(r,c)in enumerate((r,c)for r,S in enumerate(rows)for c in sorted(S))}
    eq=[]
    for a,b in combinations(range(len(cols)),2):
        s=cols[a]&cols[b]
        if s:eq.append((sum(1<<E[r,c]for r in s for c in (a,b)),1))
    z,rank,w=gauss(eq,len(E),True)
    signs=None if z is None else {k:z>>i&1 for k,i in E.items()}
    if w:
        assert sum((w>>i&1) for i in range(len(eq)))%2==1
        u=0
        for i,(e,b)in enumerate(eq):
            if w>>i&1:u^=e
        assert u==0
    return signs,rank,w

def compressed(rows,cols,root):
    n=len(rows[root]);g=n//2;group=root//g;Q=len(rows)
    mates=set(range(group*g,(group+1)*g))-{root}
    at={c//g:c for c in rows[root]};assert set(at)==set(range(n))
    vertices=set(at.values())
    edge={}
    for r in range(Q):
        if r==root or r in mates:continue
        I=tuple(sorted(c//g for c in rows[r]&vertices));assert len(I)==2 and I not in edge
        edge[I]=r
    assert set(edge)==set(combinations(range(n),2))
    widx={};anchor={};constant={}
    for i,c in at.items():
        constant[root,c]=0
    for (i,j),r in edge.items():
        constant[r,at[i]]=0;constant[r,at[j]]=1
    nv=0;fact={}
    for c in range(Q):
        if c in vertices:continue
        A=cols[c]&mates;assert len(A)==1
        t,=A;anchor[c]=t;constant[t,c]=0
        graph=defaultdict(set)
        for (i,j),r in edge.items():
            if r in cols[c]:graph[i].add(j);graph[j].add(i)
        assert set(graph)==set(range(n))-{c//g}
        assert all(len(z)==2 for z in graph.values())
        seen=set();factor=[]
        for start in sorted(graph):
            if start in seen:continue
            cur=start;next_=min(graph[start]);cyc=[]
            while cur not in seen:
                cyc.append(cur);seen.add(cur)
                r=edge[tuple(sorted((cur,next_)))]
                # incident sign equals the root-neighbor sign at the tail
                constant[r,c]=constant[r,at[cur]]
                widx[r,c]=nv
                before=cur;cur=next_;next_,=graph[cur]-{before}
            assert cur==start
            factor.append(tuple(cyc));nv+=1
        fact[c]=factor
    assert set(constant)=={(r,c)for r,S in enumerate(rows)for c in S}
    G=defaultdict(set);tag={}
    for (r,c),k in widx.items():tag[k]=anchor[c]
    eq=[];local=[];local_faces=[]
    for a,b in combinations(range(Q),2):
        s=cols[a]&cols[b]
        if not s:continue
        terms=[(r,c)for r in s for c in (a,b)]
        parity=1
        mask=0
        for key in terms:
            parity^=constant[key]
            if key in widx:mask^=1<<widx[key]
        if a in vertices or b in vertices:
            assert mask==parity==0
        elif anchor[a]==anchor[b]:
            assert mask.bit_count()==2
            x=(mask&-mask).bit_length()-1;y=mask.bit_length()-1
            G[x].add(y);G[y].add(x)
            local.append((mask,parity));local_faces.append((a,b,tuple(sorted(s))))
        else:eq.append((mask,parity))
    active=set(range(nv));comps=[]
    while active:
        a=min(active);todo=[a];active.remove(a);v=set()
        while todo:
            q=todo.pop();v.add(q)
            for w in G[q]&active:active.remove(w);todo.append(w)
        assert len({tag[w]for w in v})==1
        comps.append(v)
    if n==12:
        for t in mates:assert sum(tag[next(iter(v))]==t for v in comps)<=7
    for n0 in G:
        assert len(G[n0])>=3
    # Independent logical elimination: solve pair-only constraints, then
    # collapse them to one unknown per connected component.
    x0,rank0,cert0=gauss(local,nv,True)
    if x0 is None:
        ids=[i for i in range(len(local))if cert0>>i&1]
        mask=par=0
        for i in ids:mask^=local[i][0];par^=local[i][1]
        assert (mask,par)==(0,1)
        if PRINT_CERT and root==0:
            print('Local odd dependency at root 0:',[(local_faces[i], [k for k in range(nv) if local[i][0]>>k&1], local[i][1]) for i in ids])
        return None,nv,len(comps),None,('local',cert0.bit_count())
    assert rank0==nv-len(comps)
    anch=[tag[next(iter(v))]for v in comps]
    # After pairwise constraints each component has one free flip.
    # Flipping all components over one anchor is a row/column gauge.
    fixed={anch.index(t)for t in mates}
    retained=[i for i in range(len(comps))if i not in fixed]
    if n==12: assert len(retained)<=30
    f={k:i for i,j in enumerate(retained)for k in comps[j]}
    E=[]
    for m,b in eq:
        c=0
        for k in range(nv):
            if m>>k&1 and k in f:c^=1<<f[k]
        E.append((c,b^((x0&m).bit_count()%2)))
    y,rank,cert=gauss(E,len(retained),True)
    if y is None:return None,nv,len(comps),None,('outer',cert.bit_count())
    Z=x0^sum(1<<k for k,i in f.items() if y>>i&1)
    signs={key:value^(Z>>widx[key]&1 if key in widx else 0) for key,value in constant.items()}
    return signs,nv,len(comps),len(retained)-rank,('good',0)

def projective_lift(rows,cols,signs):
    n=len(rows[0]);g=n//2;nq=len(rows)
    # 0 central point; 1..n other fixed affine directions; all other points paired.
    axis=set(range(n+1))
    rays=[{0}|{n+1+2*(j*g+b)+k for b in range(g)for k in range(2)}for j in range(n)]
    lines=[axis]+rays
    for r,S in enumerate(rows):
        for b in range(2):
            lines.append({1+r//g}|{n+1+2*c+(b^signs[r,c])for c in S})
    assert len(lines)==n*n+n+1
    assert all(len(l)==n+1 for l in lines)
    assert all(len(x&y)==1 for x,y in combinations(lines,2))
    pairs=set()
    for l in lines:
        for p in combinations(sorted(l),2):assert p not in pairs;pairs.add(p)
    assert len(pairs)==len(lines)*(len(lines)-1)//2
    return lines

def field_plane(k):
    n=1<<k; g=n//2
    p={2:7,3:11,4:19}[k]
    def mul(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&n:a^=p
        return z
    return [[[((mul(i,j)^(2*a))>>1)for a in range(g)]for j in range(n)]for i in range(n)]

def tao():
    M=[[0,0,0,0,0,0],[0,0,1,1,2,2],[0,1,0,2,2,1],[0,1,2,0,1,2],[0,2,2,1,0,1],[0,2,1,2,1,0]]
    return [[[(a+x)%3 for a in range(3)]for x in r]for r in M]

def work(A,label,allroots=False):
    R,C=make_support(A);n=len(A);g=n//2
    old,rank,contr=literal(R,C)
    stats=[]
    for p in range(len(R)) if allroots else [0]:
        z,nv,ncomp,d,stage=compressed(R,C,p)
        assert (old is None)==(z is None)
        if z is not None:
            assert d==sum(map(len,R))-rank-(2*len(R)-1)
            assert len(projective_lift(R,C,z))==n*n+n+1
        stats.append((nv,ncomp,d,stage))
    print(label,'literal rank',rank,'literal bad circuit size',contr.bit_count(),'rooted outputs',sorted(set(stats)))
def size_bound_replay():
    from itertools import combinations_with_replacement
    L=[P for k in (8,9) for P in combinations_with_replacement(range(4,13),k)
       if sum(P)<=36 and sum(s*(s-1)//2 for s in P)>=66 and sum(s for s in P if s!=4)>=12]
    assert L==[(4,4,4,4,4,4,5,7),(4,4,4,4,4,4,6,6)]
    print('Exceptional 8/9-component size patterns',L)

PRINT_CERT=False
if __name__=='__main__':
    if len(sys.argv)>1:
        w=json.load(open(sys.argv[1]));work(w,sys.argv[1],'--all-roots' in sys.argv[2:])
    else:
        for k in (2,3,4):work(field_plane(k),f'PG2({1<<k})',k<=3)
        PRINT_CERT=True
        work(tao(),'Tao-order6',True)
        size_bound_replay()
