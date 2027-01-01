from collections import defaultdict
from functools import cache
from itertools import combinations,permutations,product

def parts(n):
    if n==0:yield ();return
    for P in parts(n-1):
        yield P+((n-1,),)
        for j in range(len(P)):
            yield P[:j]+(P[j]+(n-1,),)+P[j+1:]

def canon(n,E):
    S={tuple(sorted(x)) for x in E}
    groups=defaultdict(list)
    for i in range(n):groups[sum(i in x for x in S)].append(i)
    return min(tuple(sorted(tuple(sorted((f.index(x),f.index(y)))) for x,y in S))
               for O in product(*(permutations(groups[i]) for i in sorted(groups)))
               for f in [sum(O,())])

def cquot(n):
    out=set()
    for P in parts(n):
        a={i:j for j,B in enumerate(P) for i in B}
        E={tuple(sorted((a[i],a[(i+1)%n]))) for i in range(n)}
        if any(x==y for x,y in E):continue
        out.add((len(P),canon(len(P),E)))
    return sorted(out)

def components(n,E,S):
    alive=set(S);C=[]
    while alive:
        A={alive.pop()};Q=list(A)
        for x in Q:
            for e in E:
                if x not in e:continue
                y=e[0] if e[1]==x else e[1]
                if y in alive:
                    alive.remove(y);A.add(y);Q.append(y)
        C.append(A)
    return C

@cache
def eliminate(facs,inside,free):
    # Frozen scope sets; "inside" are variables to eliminate, free are never summed.
    if not inside:return len(free)
    z=10**9
    for x in inside:
        hit=[f for f in facs if x in f]
        U=frozenset.union(*hit)
        rest=tuple(sorted({f for f in facs if x not in f}|{U-{x}}, key=lambda s:tuple(sorted(s))))
        z=min(z,max(len(U),eliminate(rest,inside-{x},free)))
    return z

def width(n,E):
    best=(-1,None)
    V=set(range(n))
    for word in product(range(3),repeat=n):
        I={i for i in V if word[i]!=2}
        if not I or len(components(n,E,I))!=1:continue
        J={i for i in I if word[i]==0}
        K=I-J
        F=frozenset(i for i,(a,b) in enumerate(E) if (a in I)!=(b in I))
        B=frozenset(i for i,(a,b) in enumerate(E) if a in I and b in I and word[a]!=word[b])
        scopes=tuple(sorted({frozenset(i for i,(a,b) in enumerate(E) if (a in Q)!=(b in Q))
                             for Q in components(n,E,J)+components(n,E,K)},key=lambda s:tuple(sorted(s))))
        w=max(len(F),eliminate(scopes,B,F))
        if w>best[0]:best=(w,word)
    return best
if __name__=='__main__':
    from sys import argv
    for k in map(int,argv[1:] or ['4','5','6','7','8']):
        G=cquot(k)
        result=[(width(n,E),n,E) for n,E in G]
        print(k,len(G),max(result),flush=True)
