from math import comb

def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(n,r,w):
    return sum((-1)**i*C(w,i)*C(n-w,r-i) for i in range(r+1))
for n,L,expected in [(17,6,301),(15,5,297)]:
    J=list(range(L,n//2+1))
    rows=[[K(n,r,w) for w in range(n+1)] for r in range(0,n+1,2)]
    seen=0;survivors=[]
    for e in range(L):
        rest=255-int(bool(e))
        for a in range(rest+1):
            for b in range(rest-a+1):
                v=(a,b,rest-a-b)
                if sum(x*(n-2*j)**2 for x,j in zip(v,J))+bool(e)*(n-2*e)**2!=256*n-n*n:
                    continue
                seen+=1
                both=[p[0]+p[n]+2*bool(e)*p[e]+2*sum(x*p[j] for x,j in zip(v,J)) for p in rows]
                if all(x>=0 and x%512==0 for x in both):
                    survivors.append((e,v))
    assert seen==expected
    assert survivors==([(1,(112,112,30))] if n==17 else [])
    print(f"{n}-site affine codes: {seen} moments, survivors {survivors}")

palette={12,-4,-20,-36}
for k in [14,16]:
    for n in range((k//2-1)%2,k+1,2):
        T=k-2*n
        sig=(-1)**((n>>1)&1)
        assert sig*T=={2:-2,6:6,10:-10,14:14}[abs(T)]
        V={abs(A) for A in range(-128,129) if sig*(2*A-6*T) in palette}
        assert max(V)==(24 if abs(T)<=6 else 48)
    sol=[]
    for h14 in range(129):
        for h10 in range(129-h14):
            h6=4*k-16-3*h10-6*h14
            h2=128-h14-h10-h6
            if min(h2,h6)<0:
                continue
            assert -2*h2+6*h6-10*h10+14*h14==16*(2*k-24-2*(h10+h14))
            b=2*k-24-2*(h10+h14)
            if 4<=b<=k:
                sol.append(h10+h14)
    assert max(sol)==(0 if k==14 else 2)

def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a
for r in [3,4]:
    B=H([(r+2-2*x.bit_count())%3-1 for x in range(1<<r)])
    assert (max(map(abs,B)),sum(abs(x)==max(map(abs,B)) for x in B))==({3:(3,4),4:(9,1)}[r])
print("Signed palette, Parseval identity, and peak bases verified.")
