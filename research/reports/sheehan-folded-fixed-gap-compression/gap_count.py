"""Exact weighted usable-cover enumeration, exponential only in moved labels."""
from collections import Counter

def modes(gap, left, right):
    """(path-end pairs, number of rungs, multiplicity) inside one fixed gap."""
    a,b=left; c,d=right
    if gap==0:
        yield (),0,1
        yield ((a,c),),0,1
        yield ((b,d),),0,1
        yield ((a,c),(b,d)),0,1
        return
    yield ((a,c),(b,d)),0,1
    yield ((a,b),),1,1
    yield ((c,d),),1,1
    yield ((a,d if gap%2 else c),),gap,1
    yield ((b,c if gap%2 else d),),gap,1
    if gap>=2:
        yield ((a,b),(c,d)),2,gap-1

def weighted_covers(p):
    """Map (selected rungs, crossed flag) to number of usable covers."""
    if len(p)<2 or sorted(p)!=list(range(len(p))):
        raise ValueError('expected a permutation of at least two indices')
    moved=[i for i,x in enumerate(p) if i!=x]
    m=len(moved)
    if not m:return Counter({(0,0):1})
    at={i:j for j,i in enumerate(moved)}
    groups=[]
    for i in moved:
        j,k=at[i],at[p[i]]
        groups.append([((),0,1),(((2*j,2*k+1),),1,1)])
    for j,(u,v) in enumerate(zip(moved,moved[1:])):
        groups.append(list(modes(v-u-1,(2*j,2*j+1),(2*j+2,2*j+3))))

    touched=[{v for es,_,_ in group for e in es for v in e} for group in groups]
    order=sorted(range(len(groups)),key=lambda i:(min(touched[i]),max(touched[i])))
    groups=[groups[i] for i in order]
    touched=[touched[i] for i in order]
    n=2*m; D=[1,1]+[2]*(n-4)+[1,1]
    remaining=[sum(v in s for s in touched) for v in range(n)]
    endpoints=list(range(n)); result=Counter()
    def find(a):
        while endpoints[a]!=a:a=endpoints[a]
        return a
    def visit(i,rungs,multiplicity):
        if i==len(groups):
            if any(D):return
            a=find(0)
            if a==find(1):return
            ends=(a==find(n-2),a==find(n-1))
            if ends in ((True,False),(False,True)):
                result[(rungs,int(ends[1]))]+=multiplicity
            return
        for a in touched[i]:remaining[a]-=1
        for edges,cost,weight in groups[i]:
            union=[]
            for a,b in edges:
                x,y=find(a),find(b)
                if not (D[a] and D[b]) or x==y:break
                D[a]-=1;D[b]-=1;endpoints[x]=y
                union.append((a,b,x))
            else:
                if all(D[a]<=remaining[a] for a in touched[i]):
                    visit(i+1,rungs+cost,multiplicity*weight)
            for a,b,x in reversed(union):
                D[a]+=1;D[b]+=1;endpoints[x]=x
        for a in touched[i]:remaining[a]+=1
    visit(0,0,1)
    return result

def compress(p):
    moved=[i for i,j in enumerate(p) if i!=j]
    if not moved:return [0,1]
    addr={moved[0]:0}
    for i,j in zip(moved,moved[1:]):
        g=j-i-1
        small=g if g<=2 else 2+g%2
        addr[j]=addr[i]+1+small
    q=list(range(addr[moved[-1]]+1))
    for i in moved:q[addr[i]]=addr[p[i]]
    return q
