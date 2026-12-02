"""Independent literal cycles, with mark orbit checks at n=5,6,7."""
from itertools import permutations, combinations
from collections import Counter

def edge(a,b):
    return tuple(sorted((a,b)))

def edges(p):
    return frozenset(edge(a,b) for a,b in zip(p,p[1:]+p[:1]))

def cycles(n):
    for t in permutations(range(1,n)):
        if t[0]<t[-1]:
            p=(0,*t)
            yield p,edges(p)

def orbit(s,n):
    return min(tuple(sorted((eps*a+t)%n for a in s))
               for t in range(n) for eps in (-1,1))

expected={5:(1,1,0),6:(3,1,0),7:(23,2,2)}
for n in (5,6,7):
    red=edges(tuple(range(n)))
    allcycles=tuple(cycles(n))
    tags={orbit(s,n) for s in combinations(range(n),3)
          if sum((a+1)%n in s for a in s)==1}
    M=[(s,frozenset(edge(i,(i+1)%n) for i in s)) for s in sorted(tags)]
    exact=Counter()
    fail=[]
    nb=0
    for b,blue in allcycles:
        if blue&red:continue
        nb+=1
        H=[x for p,x in allcycles if x<=blue|red]
        for s,m in M:
            cnt=sum(m<=h for h in H)
            exact[cnt]+=1
            if cnt==1:fail.append((s,b))
    e=expected[n]
    assert (nb,len(tags))==e[:2] and (e[2] is None or len(fail)==e[2])
    print(n,'blue',nb,'tags',len(tags),'hist',sorted(exact.items()),'singletons',len(fail))
    if n==7:
        B=(0,3,1,6,4,2,5)
        S=(0,1,4)
        assert (S,B) in fail
        refl=tuple((2-x)%n for x in B)
        j=refl.index(0); refl=refl[j:]+refl[:j]
        if refl[1]>refl[-1]:refl=(0,*refl[:0:-1])
        assert set(fail)=={(S,B),(S,refl)} and {((1-x)%n) for x in S}==set(S)
        H=[x for p,x in allcycles if x<=edges(B)|red]
        m=frozenset(edge(i,(i+1)%n) for i in S)
        assert [h for h in H if m<=h]==[red]
        tight=[sum((m-{a})<=h for h in H) for a in sorted(m)]
        print('ord7 absolute cycles',len(H),'retained cycles after removing each mark',tight)
        assert all(z>=2 for z in tight)
        for t,b in fail: print('singleton',t,b)
