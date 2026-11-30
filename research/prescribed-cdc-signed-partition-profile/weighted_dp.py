from connected_dp import Algo,random
from functools import lru_cache
from itertools import product
from random import Random

class Signed(Algo):
    @lru_cache(None)
    def push(self,w,target):
        out=0
        while w:
            j=(w&-w).bit_length()-1
            out^=1<<target[j]
            w&=w-1
        return out

    def keep(self,states,key,s):
        t=states.setdefault(key,set())
        if self.prune:
            p,w=s
            if any(self.coarser(a,p) and self.push(w,a)==z for a,z in t):return
            small=[(a,z)for a,z in t if self.coarser(p,a) and self.push(z,p)==w]
            t.difference_update(small)
        t.add(s)

    def combine(self,x,y,i,j,connect,increment):
        px,wx=x;py,wy=y
        pp=self.join(px,py)
        if connect:pp=self.merge(pp,i,j)
        ww=self.push(wx,pp)^self.push(wy,pp)
        if increment:
            ww^=1<<pp[max(i,j)]
        return pp,ww

    @lru_cache(None)
    def solve(self,t):
        if isinstance(t,int):
            return ({(0,-1):{(self.bot,0)}},{(1<<t,t):{(self.bot,0)}})
        a,b=(self.solve(q)for q in t)
        zero,one={},{}
        for s,u in ((0,1),(1,0)):
            for (p,i),xs in a[s].items():
                for (q,j),ys in b[u].items():
                    for x,y in product(xs,ys):
                        self.keep(one,(p^q,max(i,j)),self.combine(x,y,i,j,False,True))
        for (p,i),xs in a[1].items():
            for (q,j),ys in b[1].items():
                for x,y in product(xs,ys):
                    self.keep(zero,(p^q,-1),self.combine(x,y,i,j,True,True))
        return zero,one

    def fullzero(self,x,y):
        a,b=self.solve(x),self.solve(y)
        f=leaves(x)^leaves(y)
        for s in (0,1):
            for (p,i),xs in a[s].items():
                for (q,j),ys in b[s].items():
                    if p!=q:continue
                    for u,v in product(xs,ys):
                        pp,w=self.combine(u,v,i,j,s,False)
                        if self.push(f,pp)==w:return True
        return False

@lru_cache(None)
def leaves(t):
    if isinstance(t,int):return 1<<t
    return leaves(t[0])^leaves(t[1])

@lru_cache(None)
def colors(t,s):
    if isinstance(t,int):return {s<<(2*t)}
    c,d=[i for i in (1,2,3)if i!=s]
    return {u^v for p,q in ((c,d),(d,c))for u in colors(t[0],p)for v in colors(t[1],q)}

if __name__=='__main__':
    R=Random(65181)
    total=yes=0
    for k in range(1,7):
        a=Signed(k,False);b=Signed(k,True)
        for n in range(2,13):
            for _ in range(18):
                z=R.randrange(1,n)
                x,y=random(z,k,R),random(n-z,k,R)
                truth=any(colors(x,s)&colors(y,s)for s in (1,2,3))
                assert a.fullzero(x,y)==truth,(k,x,y,truth)
                assert b.fullzero(x,y)==truth,(k,x,y,truth)
                total+=1;yes+=truth
    print(f'PASS exact ternary full-flow comparison (plain + dominated): {total} trees; {yes} satisfiable')
