"""Independent graph-only planted positive, and anchored genuine-KTS negative."""
from collections import Counter
from itertools import combinations
from json import load
from random import Random
from residual import OFF,PG,blocks,byLine,color,edge,r,validate
from pencil import pencil,prepare,candidates

def pack(v): return (v[0]%3)*3+v[1]%3
def unpack(v): return divmod(v,3)
def plus(x,y): return pack(tuple(a+b for a,b in zip(unpack(x),unpack(y))))
def neg(x): return pack(tuple(-a for a in unpack(x)))
def kscale(t,x): return pack(tuple(t*a for a in unpack(x)))

def synthetic():
    O=0
    L=tuple(l for l in range(13) if O not in OFF[l])
    G={c:i for i,l in enumerate(L) for c in sorted(set(range(13))-OFF[l]-{O})}
    label={c:h for i in range(4) for h,c in enumerate(x for x in G if G[x]==i)}
    rng=Random(723)
    for it in range(1,1000):
        s={(i,c):kscale(label[c],i) for i,l in enumerate(L) for c in OFF[l]}
        shift={(i,g):rng.randrange(9) for i in range(4) for g in range(4) if i!=g}
        for i,c in s:s[i,c]=plus(s[i,c],shift[i,G[c]])
        if not all(len({plus(s[i,c],neg(s[j,c])) for c in OFF[L[i]]&OFF[L[j]]})==6
                   for i,j in combinations(range(4),2)): continue
        W={l:[tuple(9*c+plus(z,s[i,c]) for c in sorted(OFF[l])) for z in range(9)]
           for i,l in enumerate(L)}
        E=byLine(W.values())
        assert validate(L,E)
        return L,E,W,it
    raise AssertionError("no planted fixture")

def independent_classes(L,E):
    # Distinct algorithm: common-neighbor integer masks, one choice per color.
    adj=[0]*117
    for a,b in E:
        adj[a]|=1<<b; adj[b]|=1<<a
    answers={}
    for l in L:
        a=[]
        def go(bits,cand):
            if not bits:
                yield tuple(sorted(a)); return
            m,c,b=min(((cand&(511<<(9*c))).bit_count(),c,cand&(511<<(9*c))) for c in bits)
            while b:
                x=b&-b; b^=x; v=x.bit_length()-1
                a.append(v)
                yield from go(bits-{c},cand&adj[v])
                a.pop()
        answers[l]=list(go(set(OFF[l]),(1<<117)-1))
    return answers

def independent_full(L,E,C,max_nodes=200000):
    # Exact cover all residual edges and every line/block occurrence in one model.
    all2=list(E); eids={p:i for i,p in enumerate(all2)}
    ids={(l,b):j for j,(l,b) in enumerate(((l,b) for l in L for c in OFF[l] for b in blocks(c)),len(all2))}
    RR=[]; named=[]
    byslot={i:[] for i in range(len(E)+81*len(L))}
    for l in L:
        for cc in C[l]:
            u=frozenset([eids[edge(a,b)] for a,b in combinations(cc,2)]+[ids[l,b] for b in cc])
            j=len(RR); RR.append(u); named.append((l,cc))
            for t in u:byslot[t].append(j)
    attempts=0; out=[]
    def visit(todo,C):
        nonlocal attempts
        attempts+=1
        if attempts>max_nodes: raise RuntimeError("independent control budget exceeded; no conclusion")
        if not todo:
            out.append(tuple(named[j] for j in C));return
        opts=None
        for t in sorted(todo):
            v=[j for j in byslot[t] if RR[j]<=todo]
            if not v:return
            if opts is None or len(v)<len(opts):
                opts=v
                if len(v)==1:break
        for j in opts:visit(todo-RR[j],(*C,j))
    visit(frozenset(byslot),())
    return out,attempts

def realaug():
    with open("THREE-WITNESS.json") as f:w=load(f)
    T=[None]*117
    ids={}
    for c,row in enumerate(w['parallel']):
        p=PG.index(tuple(w['labels'][c]))
        for j,t in enumerate(row):
            T[9*p+j]=t;ids[tuple(sorted(t))]=9*p+j
    W={PG.index(tuple(l)):[tuple(sorted(ids[tuple(sorted(t))] for t in a)) for a in A]
       for l,A in zip(w['lines'],w['orthogonal'])}
    L0=list(W)
    O=next(c for c in range(13) if all(c not in OFF[l] for l in L0))
    l4=next(l for l in range(13) if O not in OFF[l] and l not in L0)
    L=tuple(sorted([*L0,l4])); E=byLine(W.values())
    for c,d in combinations(sorted(OFF[l4]),2):
        dx={a:[b for b in blocks(d) if not(set(T[a])&set(T[b])) and edge(a,b) not in E] for a in blocks(c)}
        def match(i,used):
            if i==9:return ()
            a=9*c+i
            for b in dx[a]:
                if b in used:continue
                m=match(i+1,used|{b})
                if m is not None:return (edge(a,b),)+m
            return None
        q=match(0,set()); assert q is not None
        E.update(q)
    assert validate(L,E)
    return L,E,T,W

def hard_real_negative(L,T,W):
    from pencil import covers
    EE={edge(a,b) for a,b in combinations(range(117),2) if color(a)!=color(b) and not(set(T[a])&set(T[b]))}
    l4=next(a for a in L if a not in W)
    C=independent_classes([l4],EE)[l4]
    def extend(q):
        E=set()
        for rows in (*W.values(),q):
            for row in rows:
                E.update(edge(u,v) for u,v in combinations(row,2))
        if len(E)==1296: return None  # negative control deliberately has duplicate edges
        for c,d in combinations(range(13),2):
            k=r(L,c,d)
            if k==0: continue
            A,B=blocks(c),blocks(d)
            left={a:k-sum(edge(a,b) in E for b in B) for a in A}
            right={b:k-sum(edge(a,b) in E for a in A) for b in B}
            assert min(*left.values(),*right.values())>=0
            def rec(cols):
                if not cols:return ()
                a,*tail=cols
                opts=[b for b in B if right[b] and edge(a,b) in EE-E]
                for G in combinations(opts,left[a]):
                    for b in G:right[b]-=1
                    w=rec(tail)
                    for b in G:right[b]+=1
                    if w is not None:return tuple(edge(a,b) for b in G)+w
                return None
            w=rec([a for a in A if left[a]])
            if w is None:return None
            E.update(w)
        assert validate(L,E)
        return E
    for i,q in enumerate(covers(C,(b for c in OFF[l4] for b in blocks(c))),1):
        E=extend(q)
        if E is None:continue
        I=independent_classes(L,E)
        assert set(q)<=set(I[l4]) and all(set(cc)<=set(I[l]) for l,cc in W.items())
        y,n=independent_full(L,E,I)
        if y:continue
        A={}
        x=list(pencil(L,E,T,audit=A))
        assert not x
        print('genuine KTS all four separately coverable, globally incompatible',
              L,'cover trial',i,A,'independent class counts',[len(z) for z in I.values()], 'full-cover nodes',n)
        return
    raise AssertionError("no hard negative control")

def normalized(d): return frozenset((l,tuple(sorted(row))) for l,rows in d.items() for row in rows)
def run():
    L,E,W,it=synthetic(); A={}
    x=list(pencil(L,E,None,abstract_control=True,audit=A))
    I=independent_classes(L,E)
    assert set(I[L[0]])==set(candidates(L,E,None))
    y,n=independent_full(L,E,I)
    assert {normalized(p) for p in x}=={frozenset(p) for p in y}
    assert normalized(W) in {normalized(p) for p in x}
    print('abstract planted graph', 'pencil',L,'trial',it,A,'independent class counts',[len(z) for z in I.values()], 'full-cover nodes',n)
    L,E,T,W=realaug(); A={}
    x=list(pencil(L,E,T,audit=A))
    I=independent_classes(L,E)
    for l,C in W.items(): assert set(C)<=set(I[l])
    assert set(I[L[0]])==set(candidates(L,E,T))
    y,n=independent_full(L,E,I)
    assert {normalized(p) for p in x}=={frozenset(p) for p in y}
    print('genuine KTS with 3 planted and degree-valid augmentation',L,A,'independent class counts',[len(z) for z in I.values()], 'full-cover nodes',n)
    hard_real_negative(L,T,W)

if __name__=="__main__": run()
