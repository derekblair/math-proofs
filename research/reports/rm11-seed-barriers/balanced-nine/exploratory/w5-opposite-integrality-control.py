from itertools import product
import random,subprocess,sys

def direct(rows,m,e):
    active=[]
    P=(6,-2,-10,-18)
    for y,(u,s) in enumerate(rows):
        D={(s*(a-b)//8,int(a%3!=0)+int(b%3!=0)) for a in P for b in P if a+b==2*u}
        if D!={(0,0)}:active.append((y,sorted(D)))
    n=0
    for R in product(*(D for y,D in active)):
        if sum(o for d,o in R)!=m or sum(d*d for d,o in R)!=e:continue
        if all(sum((-1 if (x&y).bit_count()&1 else 1)*d for (y,_),(d,_) in zip(active,R))%16==0 for x in range(64)):
            n+=1
    return n

rng=random.Random(558)
C=[]
for k in range(100):
    R=[(6,1)]*64
    for y in rng.sample(range(64),rng.randrange(9)):
        R[y]=rng.choice((2,-2,-6,-10,-14,-18)),rng.choice((-1,1))
    C.append((R,rng.randrange(14),rng.randrange(25)))
for mu,m,e,size in ((2,16,16,16),(-2,8,32,8),(-2,8,0,4),(6,0,0,64)):
    R=[(mu if y<size else 6,1) for y in range(64)]
    C.append((R,m,e))
data=''.join(f"{m} {e} -1\n"+' '.join(f"{u} {s}" for u,s in R)+'\n' for R,m,e in C)
raw=subprocess.run([sys.argv[1]],input=data,text=True,check=True,stdout=subprocess.PIPE).stdout
count=[int(l.split("admissible=")[1]) for l in raw.splitlines() if "admissible=" in l]
want=[direct(*row) for row in C]
assert count==want,(count,want)
assert all(want[-4:])
print(len(C), "exhaustive controls matched; last four nonzero exact counts:",count[-4:])
