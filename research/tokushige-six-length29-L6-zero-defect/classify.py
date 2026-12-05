from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from pathlib import Path
V=tuple(range(5)); E=tuple(combinations(V,2)); ix={e:i for i,e in enumerate(E)}
perms=list(permutations(V))
REV=(0,1,3,2)
def get(w,x,y):
    return w[ix[x,y]] if x<y else REV[w[ix[y,x]]]
def rename(w,p):
    return tuple(get(w,p[x],p[y]) for x,y in E)
def orbit(w):
    a={rename(w,p) for p in perms}
    return a|{tuple(REV[x] for x in z) for z in a}
def gtype(w):
    d=[sum(get(w,x,y)!=0 for y in V if x!=y) for x in V]
    return ''.join(str(x) for x in sorted(d,reverse=True))
T=((10,10,10),(12,9,9),(11,11,8),(11,8,11))
def defect(v,w):
    a,b,c=(y-x for x,y in zip(T[v],T[w]))
    assert (b-a)%3==0 and a+b+c==0
    h=(b-a)//3
    return (h+a,h,h-b)
def choose(w):
    rows=[]
    for e,a in permutations(V,2):
        if get(w,e,a):continue
        r=[j for j in V if j not in (e,a)]
        for b,c,d in permutations(r):
            p=(e,a,b,c,d); z=rename(w,p)
            k=tuple(defect(z[1+j],z[4+j]) for j in range(3))
            cost=(sum(x!=(0,0,0) for x in k),sum(sum(abs(y) for y in x) for x in k))
            rows.append((cost,z,k))
    return min(rows)
def main():
    seen=set(); groups=Counter(); labels=Counter(); keys=defaultdict(set)
    out=[]
    for q in combinations(range(10),4):
        for sg in product((1,2,3),repeat=4):
            w=tuple(sg[q.index(i)] if i in q else 0 for i in range(10))
            if w in seen:continue
            o=orbit(w);seen|=o
            w=min(o);g=gtype(w);cost,z,k=choose(w)
            groups[g,cost]+=1;labels[g]+=len(o);keys[g].add(k)
            out.append((g,cost,len(o),''.join(map(str,z)),k))
    assert len(seen)==17010 and len(out)==sum(groups.values())
    Path('roster.txt').write_text(''.join(f'{g} {cost[0]} {cost[1]} {n} {z} {k}\n' for g,cost,n,z,k in sorted(out)))
    for g in sorted(labels):
        print(g,'orbits',sum(v for (h,c),v in groups.items() if h==g),'labelled',labels[g],'costs',[(c,v) for (h,c),v in sorted(groups.items()) if h==g],'key patterns',len(keys[g]))
    print(len(out),'orbits; all',len(seen),'labelled patterns')
if __name__=='__main__':main()
