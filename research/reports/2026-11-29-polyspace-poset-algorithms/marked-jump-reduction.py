"""Streaming composition of the exact histogram oracle with marked pairs."""
from itertools import combinations, product
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

def closure(pred):
    P=list(pred)
    for u in range(len(P)):
        for v in range(len(P)):
            if P[v]>>u&1:P[v]|=P[u]
    return None if any(P[v]>>v&1 for v in range(len(P))) else P

def addfactor(weight,factor):
    nxt={}
    for (i,j),a in weight.items():
        for b,c,d in factor:
            key=(i+b,j+c)
            nxt[key]=nxt.get(key,0)+a*d
    return nxt

def streaming(pred, required, forbidden, tallied, histogram):
    """Return {(original jump score, #tallied adjacencies): count}.

    histogram takes a closed acyclic predecessor-mask array and returns
    {jump score: count}. Labels in pair inputs are zero-based.
    """
    P=closure(pred)
    if P is None:raise ValueError("the original order has a cycle")
    n=len(P)
    marks=[]
    seen=set()
    for kind,pairs in enumerate([required,forbidden,tallied]):
        for u,v in pairs:
            u,v=sorted((u,v))
            if not 0<=u<v<n or (u,v) in seen or (P[v]>>u&1) or (P[u]>>v&1):
                raise ValueError("marks must be distinct, originally incomparable pairs")
            seen.add((u,v));marks.append((kind,u,v))
    s=len(marks)
    zmax=max(0,n-1)+s
    wmax=len(tallied)
    num=[[0]*(wmax+1) for _ in range(zmax+1)]
    factors=[((1,0,-1),),((0,0,1),),((0,0,1),(1,1,-1))]
    chosen=[((1,0,1),),((1,0,-1),),((1,1,1),(1,0,-1))]
    for state in product((0,1,2),repeat=s):
        V=P.copy()
        poly={(0,0):1}
        for (kind,u,v),b in zip(marks,state):
            if b==1:V[v]|=1<<u
            if b==2:V[u]|=1<<v
            poly=addfactor(poly,chosen[kind] if b else factors[kind])
        V=closure(V)
        if V is None:continue
        for deg,count in histogram(V).items():
            for (i,j),a in poly.items():
                num[i+deg][j]+=count*a
    for _ in marks:
        running=[0]*(wmax+1)
        for row in num:
            for i,v in enumerate(row):
                running[i]+=v
                row[i]=running[i]
        assert not any(num[-1]), "nonexact polynomial division"
        num.pop()
    assert all(v>=0 for row in num for v in row)
    return {(i,j):v for i,row in enumerate(num) for j,v in enumerate(row) if v}

def ordinary_oracle():
    path=Path(__file__).with_name("jump-hist-polyspace.py")
    spec=spec_from_file_location("jump_hist_internal",path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    def histogram(P):
        return {max(0,len(P)-1)-b:c for b,c in module.whole(P).items()}
    return histogram

def brute(P,R,F,Q):
    from itertools import permutations
    from collections import Counter
    out=Counter()
    for word in permutations(range(len(P))):
        seen=0
        for y in word:
            if P[y]&~seen:break
            seen|=1<<y
        else:
            score=sum(not (P[y]>>x&1) for x,y in zip(word,word[1:]))
            adj={tuple(sorted((x,y))) for x,y in zip(word,word[1:])}
            if set(R)<=adj and not set(F)&adj:
                out[(score,len(set(Q)&adj))]+=1
    return dict(out)

def main():
    from random import Random
    rng=Random(0x04811)
    h=ordinary_oracle()
    cases=0
    for n in range(8):
        for trial in range(15):
            perm=list(range(n));rng.shuffle(perm)
            P=[0]*n
            for i,j in combinations(range(n),2):
                if rng.randrange(5)<trial%5:P[perm[j]]|=1<<perm[i]
            P=closure(P)
            choices=[(u,v) for u,v in combinations(range(n),2) if not ((P[u]>>v&1) or (P[v]>>u&1))]
            rng.shuffle(choices)
            parts=[[],[],[]]
            for e in choices[:trial%5]:parts[rng.randrange(3)].append(e)
            x=streaming(P,*parts,h)
            assert x==brute(P,*parts),(P,parts,x,brute(P,*parts))
            cases+=1
    print(cases,"actual polynomial-space oracle / literal permutation comparisons")

if __name__=="__main__":
    main()
