"""Enumerate the pressure-four cluster supports in the no-contact branch."""
from bridges import *
import json,sys

def census(m):
    base={1,2,4,8,*[7][:m]}
    C,_=contact_reps(m,0)
    rem=tuple(x for x in range(256) if x.bit_count()%2 and x not in base|set(B)|set(C)|{7,11,13,14,16,32,64,128} and pressure(base|{x})<=12)
    covered=set().union(*(N(x) for x in base))
    assert all(not N(x)&covered for x in rem)
    syms=[]
    for a,b in product(permutations(range(4)) if m==0 else (z+(3,) for z in permutations(range(3))),permutations(range(4,8))):
        syms.append({x:sum(1<<(a+b)[j] for j in range(8) if x>>j&1) for x in rem})
    conflict={x:{y for y in rem if (x^y).bit_count()==2} for x in rem}
    rays=[sum(1<<j for j,y in enumerate(rem) if x!=y and y not in conflict[x]) for x in rem]
    def ext(R,k,Z):
        if k==0:
            yield tuple(sorted(Z));return
        while R.bit_count()>=k:
            b=R&-R;R^=b;j=b.bit_length()-1
            yield from ext(R&rays[j],k-1,(*Z,rem[j]))
    visited=set()
    count_representatives=count_extensions=0
    out=[]
    for k in (3,4):
        for z in combinations(rem,k):
            if z in visited:continue
            zz=set(z)
            if not all(conflict[x]&zz for x in z) or pressure(z)!=4:continue
            visited|={tuple(sorted(s[x] for x in z)) for s in syms}
            count_representatives+=1
            want=14-len(base)-len(z)
            mask=sum(1<<j for j,x in enumerate(rem) if x not in zz and not conflict[x]&zz)
            seen=set()
            S=[g for g in syms if zz=={g[x] for x in z}]
            for b in ext(mask,want,()):
                count_extensions+=1
                if b in seen:continue
                seen|={tuple(sorted(g[x] for x in b)) for g in S}
                out.append(tuple(sorted(base|zz|set(b))))
    return out, count_representatives, count_extensions
if __name__=='__main__':
    for m in (0,1):
        out, shapes, labelled=census(m)
        print(m,len(out),shapes,labelled,flush=True)
        with open(f'isolated-extension-{m}.json','w') as f:json.dump(out,f)
