"""Synthetic defensive verification of a fixed nested receipt certificate."""
from collections import Counter
from itertools import combinations, product
from math import inf
from random import Random


def necessary_false_authorities(tree):
    """Leaf None: potentially retained. A named leaf: erased unless its signer is false."""
    ids = {}
    def flatten(x):
        if x is None:
            return ("const", 1)
        if not isinstance(x, tuple):
            return ("id", ids.setdefault(x,len(ids)))
        k, xs = x
        assert 1 <= k <= len(xs)
        pairs = [flatten(y) for y in xs]
        def balanced(ys):
            if len(ys)==1:
                return ys[0]
            j=len(ys)//2
            return ("add", k, balanced(ys[:j]), balanced(ys[j:]))
        return ("test", k, balanced(pairs))
    binary=flatten(tree)
    total=Counter()
    def tally(x):
        if x[0]=="id":
            total[x[1]]+=1
        elif x[0]=="test":
            tally(x[2])
        elif x[0]=="add":
            tally(x[2]);tally(x[3])
    tally(binary)

    def relax(T,key,value):
        if key not in T or value<T[key]:
            T[key]=value
    def walk(x):
        op=x[0]
        if op=="const":
            return Counter(),0,{(0,x[1]):0},0
        if op=="id":
            a=x[1]
            bits=0 if total[a]==1 else 1<<a
            return Counter({a:1}),bits,{(0,0):0,(bits,1):int(not bits)},int(bool(bits))
        if op=="test":
            C,bs,old,width=walk(x[2])
            new={}
            for (mask,value),cost in old.items():
                relax(new,(mask,int(value>=x[1])),cost)
            return C,bs,new,width
        A,oa,L,w=walk(x[2])
        B,ob,R,v=walk(x[3])
        C=A+B
        boundary=sum(1<<a for a,n in C.items() if n<total[a])
        active=oa|ob
        here=active&~boundary
        by_left,by_right={},{}
        for (mask,value),cost in L.items():
            by_left.setdefault(mask,[]).append((value,cost))
        for (mask,value),cost in R.items():
            by_right.setdefault(mask,[]).append((value,cost))
        # Every active signer crosses at least two of left, right and parent.
        assert 2*active.bit_count() <= oa.bit_count()+ob.bit_count()+boundary.bit_count()
        out={}
        mask=active
        while True:
            charged=(mask&here).bit_count()
            for a,ca in by_left.get(mask&oa,()):
                for b,cb in by_right.get(mask&ob,()):
                    relax(out,(mask&boundary,min(x[1],a+b)),ca+cb+charged)
            if not mask:
                break
            mask=(mask-1)&active
        return C,boundary,out,max(w,v,boundary.bit_count())
    _,boundary,table,width=walk(binary)
    assert not boundary
    return table.get((0,1),inf),width


def brute(tree):
    names=set()
    def collect(x):
        if isinstance(x,tuple):
            for a in x[1]:
                collect(a)
        elif x is not None:
            names.add(x)
    def qualified(x,F):
        if isinstance(x,tuple):
            k,ys=x
            return sum(qualified(y,F) for y in ys)>=k
        return x is None or x in F
    collect(tree)
    for k in range(len(names)+1):
        if any(qualified(tree,set(F)) for F in combinations(sorted(names),k)):
            return k
    return inf


def random_tree(rng,n):
    if n==1:
        return rng.choice([None]+list(range(6)))
    split=[0]+sorted(rng.sample(range(1,n),rng.randint(1,min(n-1,5))))+[n]
    return (rng.randint(1,len(split)-1),
            [random_tree(rng,b-a) for a,b in zip(split,split[1:])])


def main():
    rng=Random(202612031624)
    sizes=Counter()
    for _ in range(1600):
        T=random_tree(rng,rng.randint(1,18))
        p,w=necessary_false_authorities(T)
        assert p==brute(T)
        sizes[w]+=1
    reductions=0
    for n,m in [(3,4),(4,4),(6,5)]:
        for _ in range(100):
            blocks=[{i for i in range(n) if rng.randrange(2)} for _ in range(m)]
            groups=[[j for j,S in enumerate(blocks) if i in S] for i in range(n)]
            if not all(groups):
                continue
            tree=(n,[(1,G) for G in groups])
            cover=min(k for k in range(m+1)
                      if any(len(set().union(*(blocks[j] for j in F)))==n
                             for F in combinations(range(m),k)))
            assert necessary_false_authorities(tree)[0]==cover
            reductions+=1
    # Four OR groups, all leaves nominally erased, one signer spans all groups.
    tree=(4,[(1,["common",f"unique-{j}"])for j in range(4)])
    assert necessary_false_authorities(tree)==(1,1)
    unique=(4,[(1,[f"other-{j}",f"unique-{j}"])for j in range(4)])
    assert necessary_false_authorities(unique)==(4,0)
    # Large instance: a chain of 256 groups shares only adjacent signers.
    local=(256,[(1,[j,j+1]) for j in range(256)])
    assert necessary_false_authorities(local)==(128,2)
    print("1600 independent full authority-subset fixtures;",reductions,
          "literal set-cover controls; tested crossing widths",sorted(sizes.items()))
    print("adjacent 256-group arrangement:",necessary_false_authorities(local),
          "(deficit, width)")


if __name__=="__main__":
    main()
