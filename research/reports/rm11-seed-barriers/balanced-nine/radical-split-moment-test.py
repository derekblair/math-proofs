"""Necessary radical-split bounds using 64 Walsh pairs. Not a full search."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

PAL = {6,-2,-10,-18}

def solve(a,k,write_masks=None):
    active=[sum((x&z).bit_count()%2==0 for x in range(128)) for z in range(1,128)]
    assert all(n==64 for n in active)
    opts=[]
    for x in a:
        opts.append([(t,1 if x-3*t in PAL else -1) for t in range(-k,k+1,2)
                     if (x+t-2)%4==0 and (x-3*t in PAL or 3*t-x in PAL)])
    stats=Counter()
    for z in range(1,128):
        for h in (0,1):
            allowed=0
            sign=1-2*h
            # For each split, track independent second and cross-moment bounds.
            lo=[[0]*4 for _ in range(k+1)]
            hi=[[0]*4 for _ in range(k+1)]
            keep=(1<<(k+1))-1
            qmax=12-k
            for y in range(128):
                yp=y^z
                if y>yp: continue
                assert (a[y]+a[yp])%2==0 and (a[y]-a[yp])%2==0
                aa,bb=(a[y]+a[yp])//2,(a[y]-a[yp])//2
                choices=[((t+v)//2,(t-v)//2) for (t,s),(v,r) in product(opts[y],opts[yp])
                         if r==sign*s]
                for i in range(k+1):
                    if not (keep>>i)&1: continue
                    legal=[(u*u,v*v,aa*u,bb*v) for u,v in choices
                           if abs(u)<=i and abs(v)<=k-i and (u-i)%2==0 and (v-k+i)%2==0]
                    if not legal:
                        keep^=1<<i
                        continue
                    for j,col in enumerate(zip(*legal)):
                        lo[i][j]+=min(col);hi[i][j]+=max(col)
                if not keep: break
            for i in range(k+1):
                if not (keep>>i)&1: continue
                stats["local"]+=1
                b=k-i
                if not (lo[i][0]<=64*i<=hi[i][0] and lo[i][1]<=64*b<=hi[i][1]):
                    continue
                stats["second"]+=1
                if any(lo[i][2]<=64*(i-p)<=hi[i][2] and lo[i][3]<=64*(b-q)<=hi[i][3]
                       for p in range(min(i,qmax)+1) for q in range(min(b,qmax-p)+1)):
                    stats["cross"]+=1
                    allowed |= 1<<i
            if write_masks is not None:
                print(z,h,allowed,file=write_masks)
    return stats

def check_identity():
    from random import Random
    rng=Random(1422)
    for j in range(32):
        k=10+j%3;z=rng.randrange(1,128)
        f=[rng.choice((-1,0,1)) for _ in range(128)]
        P=rng.sample(range(128),k)
        c={x:(f[x] or rng.choice((-1,1))) for x in P}
        counts=[sum(((z&x).bit_count()%2)==h for x in P) for h in (0,1)]
        totals=[sum(((z&x).bit_count()%2)==h and f[x]!=0 for x in P) for h in (0,1)]
        E=[0,0];C=[0,0]
        for y in range(128):
            yp=y^z
            if y>yp: continue
            ch=lambda w,x:-1 if (w&x).bit_count()%2 else 1
            t,tp=(sum(c[x]*ch(w,x) for x in P) for w in (y,yp))
            a,ap=(sum(f[x]*ch(w,x) for x in range(128)) for w in (y,yp))
            for h,sgn in enumerate((1,-1)):
                u=(t+sgn*tp)//2; v=(a+sgn*ap)//2
                E[h]+=u*u; C[h]+=u*v
        assert E==[64*x for x in counts] and C==[64*x for x in totals]
    print("32 direct radical-split moment controls passed",flush=True)

if __name__=="__main__":
    source=Path(sys.argv[1]).read_text().splitlines()
    complete={tuple(map(int,l.split()[1:3])) for l in source if l.startswith("closed-search ")}
    check_identity()
    tally=Counter()
    for l in Path("k10-12/local.jobs").read_text().splitlines():
        j,k,w=map(int,l.split())
        if (j,k) in complete: continue
        raw=Path(f"k10-12/rep-11-7-{j}.base").read_text().split()
        a=list(map(int,raw[129:257]))
        assert len(a)==128
        st=solve(a,k)
        vals=[st[x] for x in ("local","second","cross")]
        print(j,k,*vals,flush=True)
        tally["cases"]+=1
        tally["rejected"]+=vals[-1]==0
    print(dict(tally),flush=True)
