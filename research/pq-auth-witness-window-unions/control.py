from itertools import combinations, product

def parts(live, nbr):
    out = set()
    while live:
        f = live & -live
        c = f
        while f:
            q = f & -f
            f ^= q
            add = nbr[q.bit_length()-1] & live & ~c
            c |= add
            f |= add
        live ^= c
        out.add(c)
    return out

def unions(windows):
    out = {0}
    for w in windows:
        out.update({a | w for a in out})
    return out

def mask(a,b):
    return (1<<b)-(1<<a)

histories = profiles = graph_checks = 0
for n in range(2,13):
    V=(1<<n)-1
    nbr=[((1<<(i+1))|(1<<(i-1) if i>0 else 0)) & V for i in range(n)]
    for w in range(1,n):
        W=[mask(a,a+w) for a in range(n-w+1)]
        A=unions(W)
        cs=set().union(*(parts(V^a,nbr) for a in A))
        cs_nonempty=set().union(*(parts(V^a,nbr) for a in A-{0}))
        expected={mask(a,b) for a in range(n) for b in range(a+1,n+1) if (a==0 or a>=w) and (b==n or n-b>=w)}
        assert cs==expected
        assert cs_nonempty==expected-{V}
        assert all(V^c in A and parts(c,nbr)=={c} for c in expected)
        m=max(n-2*w,0)
        assert len(expected)==1+2*(n-w)+m*(m+1)//2
        histories+=len(A)
        profiles+=1

for n in range(1,5):
    V=(1<<n)-1
    pairs=list(combinations(range(n),2))
    generators=[tuple(range(1,1<<n)),tuple(1<<i for i in range(n)),*(g for k in range(3) for g in combinations(range(1,1<<n),k))]
    for flags in product((0,1),repeat=len(pairs)):
        nbr=[0]*n
        for take,(i,j) in zip(flags,pairs):
            if take:
                nbr[i]|=1<<j
                nbr[j]|=1<<i
        for g in generators:
            A=unions(g)
            cs=set().union(*(parts(V^a,nbr) for a in A))
            for c in cs:
                compatible={a for a in A if a&c==0}
                largest=0
                for a in compatible: largest|=a
                assert largest in A and c in parts(V^largest,nbr)
                assert all((V^largest)&~(V^a)==0 for a in compatible)
                graph_checks+=1
print('window_profiles',profiles,'distinct_window_histories',histories,'arbitrary_graph_component_checks',graph_checks)

two_profiles=two_demands=two_pairs=0
for n in range(2,13):
    V=(1<<n)-1
    nbr=[((1<<(i+1))|(1<<(i-1) if i>0 else 0)) & V for i in range(n)]
    for w in range(1,n):
        W=[mask(a,a+w) for a in range(n-w+1)]
        A={0,*W,*(a|b for a,b in combinations(W,2))}
        interior={(V^raw,c) for raw in A for c in parts(V^raw,nbr) if c&1==0 and c>>(n-1)==0}
        roster={(V^(mask(a-w,a)|mask(b,b+w)), mask(a,b)) for a in range(w,n-w) for b in range(a+1,n-w+1)}
        assert interior==roster
        marked=[]
        for L,C in interior:
            a=(C&-C).bit_length()-1
            b=C.bit_length()-1
            marked.append((a,b+w,L,C))
        for (a,b,L,C),(p,q,J,F) in combinations(marked,2):
            assert bool((C&~J)|(F&~L))==(max(a,p)<=min(b,q))
            two_pairs+=1
        ends=[]
        for a,b,_,_ in sorted(marked):
            use=next((i for i,x in enumerate(ends) if x<a),None)
            if use is None: ends.append(b)
            else: ends[use]=b
        d=max((sum(a<=x<=b for a,b,_,_ in marked) for x in range(n)),default=0)
        m=max(0,n-2*w)
        formula=max((sum(max(0,m-max(a,x-w)+1) for a in range(1,min(m,x)+1)) for x in range(1,m+w+1)),default=0)
        assert len(ends)==d==formula
        two_profiles+=1
        two_demands+=len(roster)
print('two_window_profiles',two_profiles,'interior_demands',two_demands,'conflict_pairs',two_pairs)
