from itertools import combinations,product
from functools import lru_cache
from scout3 import D
pairs=tuple(combinations(range(4),2))
rank={p:i for i,p in enumerate(pairs)}

@lru_cache(None)
def matrices(delta):
    R=(0,*delta)
    found=[]
    for a,b,c in product(R,repeat=3):
        for x,y in product(R,repeat=2):
            if x<a+b+2 or y<b+c+2 or (x-a-b)%2 or (y-b-c)%2:continue
            for z in R:
                if z>=max(a+y,c+x)+2 and not (z-a-b-c)%2:
                    found.append((a,x,z,b,y,c))
    return tuple(found)

def domain():
    for L in (16,32):
        for c in combinations(range(3,L-1,2),3):
            yield tuple(L-d for d in reversed((1,*c)))+(L,)

if __name__=='__main__':
    from sys import argv
    if 'pure' in argv:
        from cover4rings_fast import search
    else:
        from cover4rings_native import search
    for i,S in enumerate(domain()):
        if len(argv)>1 and i%int(argv[2])!=int(argv[1]):continue
        ans=search(S,roots=tuple(range((S[-1]+1)//2)))
        print(i,S,ans,flush=True)
