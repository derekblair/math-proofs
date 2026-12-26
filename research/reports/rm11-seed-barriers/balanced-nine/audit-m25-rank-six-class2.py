"""Independent direct pair construction and capacity stage for class 2."""
from pathlib import Path
from math import gcd
from functools import lru_cache
from collections import Counter
import sys

P={6,-2,-10,-18}
@lru_cache(None)
def local(A,B,k,p,h):
    e=(-1)**h
    out=set()
    for u in range(-k,k+1,2):
        if (A+u-2)%4:continue
        s=1 if A-3*u in P else -1 if 3*u-A in P else 0
        if not s:continue
        for v in range(-k,k+1,2):
            if (B+v-2)%4 or e*s*(B-3*v) not in P:continue
            a=(u+e*v)//2;b=(u-e*v)//2
            if abs(a)>p or abs(b)>k-p or (a-p)%2 or (b-k+p)%2:continue
            out.add((a*a,b*b,s*a,(A+e*B)*a,(A-e*B)*b,
                     a*a-8*s*a,(A+e*B)*a-16*s*a,
                     (A+e*B)*a+(A-e*B)*b))
    return sorted(out)

def main(d):
    t=(d/'case-6-2.base').read_text().split()
    F=list(map(int,t[1:65]))*2;A=list(map(int,t[65:]))+[0]*64
    w=sum(bool(f) for f in F)
    assert sum(a%3!=0 for a in A)==8 and (109-w)%3==0
    stable=[(12,2),(12,3),(14,1),(14,2),(14,3),(16,0),(16,1),(16,2),(18,0)]
    for k,q in stable:
        log=(d/f'moment-6-2 base-{k}.log').read_text().splitlines()
        assert log[-1]==f'terminal {len(log)-1}'
        mass={int(a.split()[6])//16 for a in log[:-1]
              if int(a.split()[4])==q and int(a.split()[6])>=0 and int(a.split()[6])%16==0}
        r=Counter()
        for p in mass:
            for z in range(1,128):
                Ys=[y for y in range(128) if y<(y^z)]
                for h in (0,1):
                    for a in range(max(0,q-k+p),min(q,p)+1):
                        r['raw']+=1
                        up=sum(not f and (x&z).bit_count()%2!=h for x,f in enumerate(F))-(k-p-q+a)
                        need=2*k-2*((109-w)//3)+4*q
                        if up<need:continue
                        r['capacity']+=1
                        if p==0 and any(A[y]==A[y^z]==0 for y in Ys):
                            r['zero pair']+=1;continue
                        menus=[local(A[y],A[y^z],k,p,h) for y in Ys]
                        if any(not m for m in menus):
                            r['empty menu']+=1;continue
                        goal=(64*p,64*(k-p),8*p,128*(p-a),128*(k-p-q+a),
                              0,-128*a,128*(k-q))
                        ok=True
                        for i,g in enumerate(goal):
                            c=[{v[i] for v in M} for M in menus]
                            L=sum(map(min,c));H=sum(map(max,c))
                            if not L<=g<=H:
                                r['interval']+=1;ok=False;break
                            D=gcd(*(x-min(v) for v in c for x in v))
                            if D and (g-L)%D:
                                r['congruence']+=1;ok=False;break
                        if ok:r['live']+=1
        assert r['live']==0
        print(k,q,*(r[key] for key in ('raw','capacity','zero pair','empty menu','interval','congruence','live')))
if __name__=='__main__':main(Path(sys.argv[1]))
