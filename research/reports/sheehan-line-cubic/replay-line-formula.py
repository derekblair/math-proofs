"""Literal Hamilton cycles versus the base-cycle/matching-bit formula."""
from itertools import combinations, product
from collections import Counter

def edge(a,b):
    return (a,b) if a<b else (b,a)

def ring(seq):
    return tuple(edge(a,b) for a,b in zip(seq,seq[1:]+seq[:1]))

def matches(U,red):
    if not U:
        yield ()
        return
    x,*tail=U
    for y in tail:
        if (x,y) not in red:
            for m in matches(tuple(z for z in tail if z!=y),red):
                yield ((x,y),*m)

def cycles(n,es):
    adj=[[] for _ in range(n)]
    for j,(v,w) in enumerate(es):
        adj[v].append((w,1<<j)); adj[w].append((v,1<<j))
    seq=[0]
    def go(cur,used,mask):
        if len(seq)==n:
            if seq[1]<seq[-1]:
                for v,b in adj[cur]:
                    if v==0:yield tuple(seq),mask|b
            return
        for v,b in adj[cur]:
            bit=1<<v
            if used&bit:continue
            seq.append(v)
            yield from go(v,used|bit,mask|b)
            seq.pop()
    yield from go(0,1,0)

def audit(n,base):
    line=[(i,j) for i,j in combinations(range(len(base)),2) if set(base[i])&set(base[j])]
    lid={e:i for i,e in enumerate(line)}
    bid={e:i for i,e in enumerate(base)}
    H={mask for C,mask in cycles(len(base),line)}
    full=(1<<len(line))-1
    D={c for c in H if c^full in H}
    active=[]
    predicted=set()
    for C,mask in cycles(n,base):
        M=[i for i in range(len(base)) if not mask>>i&1]
        at={v:(j,k) for j,k in enumerate(M) for v in base[k]}
        Cedges=tuple(bid[t] for t in ring(C))
        locals=[]
        for e,f in line:
            v=(set(base[e])&set(base[f])).pop()
            j,k=at[v]
            first=base[k][0]==v
            locals.append((j,first if k in (e,f) else not first))
        active.append(locals)
        for opts in product((False,True),repeat=n//2):
            line_walk=[]
            for i,v in enumerate(C):
                j,k=at[v]
                if (base[k][0]==v)==opts[j]:line_walk.append(k)
                line_walk.append(Cedges[i])
            l=sum(1<<lid[e] for e in ring(tuple(line_walk)))
            assert l not in predicted
            predicted.add(l)
    assert predicted==D and len(D)==len(active)*(1<<(n//2))
    result=Counter()
    for size in (1,2,3):
        tally=Counter()
        for d in D:
            for a in combinations([i for i in range(len(line)) if d>>i&1],size):
                tally[a]+=1
        for a in combinations(range(len(line)),size):
            calc=0
            for local in active:
                vals={local[j] for j in a}
                bits={b for b,v in vals}
                if len(bits)==len(vals):calc+=1<<(n//2-len(bits))
            assert tally[a]==calc
            result['queries']+=1
            if calc==1:
                result['singleton_decomposable']+=1
                disj=len(set(x for j in a for x in line[j]))==2*len(a)
                if disj and size==3:
                    result['matching_triple_decomp_singleton']+=1
                    mm=sum(1<<e for e in a)
                    num=sum((mm&h)==mm for h in H)
                    assert num>=2
                    result['ordinary_rescues']+=1
    return len(D),len(H),result

for n in (4,6,8):
    red=set(ring(tuple(range(n))))
    graphs=ds=hs=0;T=Counter()
    for m in matches(tuple(range(n)),red):
        a,b,c=audit(n,sorted(red|set(m)))
        graphs+=1;ds+=a;hs+=b;T.update(c)
    print('base order',n,'presentations',graphs,'labelled decomposition cycles',ds,
          'literal line cycles',hs,dict(T),flush=True)
