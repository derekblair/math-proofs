"""Public synthetic recovery schedules. No interactive interfaces or key material."""
from itertools import product
from fractions import Fraction as F

def selected(R,c,t):
    active=set()
    w={i:0 for i in c}
    dual=0
    choices=[]
    for E in R:
        while len(active & E)<t:
            row=E-active
            i=min(row,key=lambda j:(c[j]-w[j],j))
            a=c[i]-w[i]
            assert a>=0
            dual+=a*(t-len(active&E))
            for j in row: w[j]+=a
            active.add(i)
        # During this epoch the activation loop never exceeds t eligible activations;
        # if it bought any, all active eligible lie in the chosen t.
        choices.append(sorted(active & E)[:t])
    A=sum(c[j] for j in active)
    return choices,A,dual

def brute(R,c,C,t):
    opts={tuple(e):[tuple(z for z in e if (g>>z)&1)
        for g in range(1<<len(c)) if g.bit_count()==t and all(not (g>>j)&1 or j in e for j in c)]
        for e in R}
    from collections import Counter
    best=None
    for seq in product(*(opts[tuple(e)] for e in R)):
        q=Counter(z for row in seq for z in row)
        w=sum(c[z]*((x+C[z]-1)//C[z]) for z,x in q.items())
        best=w if best is None else min(best,w)
    return best

def priced(R,c,C,t):
    from collections import Counter
    price={i:F(c[i],C[i]) for i in c}
    activation={i:c[i]-price[i] for i in c}
    credit={i:F(0) for i in c}
    active={i for i in c if not activation[i]}
    used=Counter(); D=F(0)
    for E in R:
        p=F(0); S=set()
        while len(S)<t:
            J=E-S
            def event(i):
                if i in active:
                    assert p<=price[i]
                    return price[i]
                return max(p,price[i])+activation[i]-credit[i]
            i=min(J,key=lambda j:(event(j),j))
            q=event(i)
            assert q>=p
            D+=(q-p)*(t-len(S))
            for j in J-active:
                credit[j]+=max(0,q-max(p,price[j]))
                assert credit[j]<=activation[j]
            p=q
            assert p>=price[i]
            if i not in active:
                assert credit[i]==activation[i]
                active.add(i)
            S.add(i);used[i]+=1
    V=sum(activation[i]+price[i]*u for i,u in used.items())
    P=sum(c[i]*((u+C[i]-1)//C[i]) for i,u in used.items())
    return P,V,D

def multi():
    from collections import Counter
    count=0
    for masks in product(range(1,16),repeat=3):
        R=[{i for i in range(4) if (u>>i)&1} for u in masks]
        k=max(map(len,R))
        for t in range(1,min(map(len,R))+1):
            for weight in ((1,1,1,1),(1,5,4,2),(2,9,3,10),(20,20,20,1)):
                c=dict(enumerate(weight))
                q,A,D=selected(R,c,t)
                loads=Counter(j for row in q for j in row)
                assert len(loads)==len(set(j for row in q for j in row))
                U=brute(R,c,{j:3 for j in c},t)
                r=k-t+1
                assert D<=U and A<=r*D
                caps=tuple(1+((j+masks[j%3])%3) for j in c)
                C=dict(enumerate(caps))
                B=brute(R,c,C,t)
                W=sum(c[j]*((x+C[j]-1)//C[j]) for j,x in loads.items())
                prices=[F(c[j],C[j]) for j in c]
                rho=max(prices)/min(prices)
                assert W <= ((1-F(1,max(caps)))*r+rho)*B
                paid,virtual,dual=priced(R,c,C,t)
                assert paid<=virtual<=r*dual<=r*(2-F(1,max(caps)))*B
                if weight==(1,1,1,1):
                    for C0 in (1,2,3):
                        W=sum((x+C0-1)//C0 for x in loads.values())
                        B=brute(R,c,{j:C0 for j in c},t)
                        assert W<=(r+1-F(r,C0))*B
                count+=1
    return count

def two():
    seen=0
    for C in range(1,5):
        for E in product(range(4),repeat=6):
            # low bit identifies snapshotted role; high bit protected demand.
            Q={(0,0):0};g=[0,0];m=0
            for e in E:
                r=e%2;t=e//2;s=1-r
                g[r]=0
                if t:
                    if g[s]==0:g[s]=C;m+=1
                    g[s]-=1
                H={}
                for p,a in Q.items():
                    ways=[(p[s],0),(C,1)]
                    for slots,b in ways:
                        if slots<t:continue
                        q=(slots-t,0) if s==0 else (0,slots-t)
                        H[q]=min(H.get(q,a+b),a+b)
                Q=H
            assert m==min(Q.values())
            seen+=1
    return seen
if __name__=='__main__':
    print('sparse two-role schedules:',two())
    print('weighted online cover + capacities:',multi())
