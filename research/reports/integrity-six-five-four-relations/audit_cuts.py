"""Independent cut oracle over full unpruned fixed-profile catalogues."""
from subprocess import run
from pathlib import Path
from functools import cache
from itertools import permutations, combinations
from audit import RELATIONS, middle_types, bits

def full_rows(exe,s,k,m,d):
    t=run([exe,s,str(k),str(m),str(d),'emit'],text=True,capture_output=True,check=True)
    return [tuple(map(int,row.split())) for row in t.stdout.splitlines()]

def allowed(s,m):
    types=[middle_types(s)[i] for i in bits(m)]
    tables=[]
    for perm in permutations(range(5)):
        loc={j:i for i,j in enumerate(perm)}
        if any(loc[a]>=loc[b] for a,b in RELATIONS[s]): continue
        buckets={}
        for d,u in types:
            ep=(max(loc[x] for x in d),min(loc[x] for x in u))
            buckets.setdefault(ep,[]).append((d,u))
        if any(max(len(u-v)+len(e-d),len(v-u)+len(d-e))<2
               for fam in buckets.values() for (d,u),(e,v) in combinations(fam,2)):
            continue
        for c in range(6):
            T=[]
            for is_upper in (True,False):
                cut=(5-c) if is_upper else c
                flips=lambda i: (4-loc[i]) if is_upper else loc[i]
                T.append([0]+[min(cut,min(flips(i) for i in bits(x))) for x in range(1,32)])
            tables.append(T)

    @cache
    def mask(supports,is_upper):
        k=int(not is_upper)
        bad=[(x,y) for x,y in combinations(bits(supports),2)
             if max((x&~y).bit_count(),(y&~x).bit_count())<2]
        return sum(1<<i for i,T in enumerate(tables) if not any(T[k][x]==T[k][y] for x,y in bad))

    def test(a,b):
        return bool(mask(a,True)&mask(b,False))
    return test

if __name__=='__main__':
    for s in RELATIONS:
        masks=list(map(int,Path(s+'-orbit-masks.txt').read_text().splitlines()))
        count=found=0
        for m,k,d in [(masks[0],3,0),(masks[len(masks)//2],5,1),(masks[-1],7,0)]:
            check=allowed(s,m)
            before=full_rows('./generator',s,k,m,d)
            after=full_rows('./cut-generator',s,k,m,d)
            assert after==[(a,b,m) for a,b,m in before if check(a,b)]
            count+=len(before);found+=len(after)
        print(s,count,'unpruned rows;',found,'independently matching common-cut rows')
