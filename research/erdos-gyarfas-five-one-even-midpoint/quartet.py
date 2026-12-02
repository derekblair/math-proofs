from itertools import permutations,product,combinations
def deficit_matrices(delta):
    a,b,c=sorted(delta)
    if a%2==0:
        even=[x for x in (a,b,c) if x%2==0]
        if len(even)==2:
            p,q=even
            yield (0,p,q,0,p,0) # lex-pairs: 01 02 03 12 13 23
        return
    for e,f,g in ((0,0,0),(a,a,a),(0,a,0),(a,0,a)):
        if (e+f-b)%2 or (f+g-b)%2 or (e+f+g-c)%2:continue
        if e+f+2>b or f+g+2>b or max(b+e,b+g)+2>c:continue
        yield (e,b,c,f,b,g)
def fits(d):
    d=dict(d)
    D=lambda a,b:d[min(a,b),max(a,b)]
    out=set()
    for a,b,c,z in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        x=D(a,b)+D(a,c)-D(b,c)
        y=D(c,z)+D(a,c)-D(a,z)
        if x%2 or y%2:continue
        p=[None]*4;p[a]=x//2;p[b]=D(a,b)-p[a];p[c]=y//2;p[z]=D(c,z)-p[c]
        stem=D(a,c)-p[a]-p[c]
        if min(*p,stem)<0:continue
        group={a,b}
        if any(p[i]+p[j]+(stem if ((i in group)!=(j in group)) else 0)!=D(i,j) for i,j in combinations(range(4),2)):continue
        if not stem:K=(tuple(p),0,())
        else:K=(tuple(p),stem,tuple(sorted(group)))
        out.add(K)
    return sorted(out)
