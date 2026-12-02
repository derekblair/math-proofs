from itertools import permutations
from collections import Counter
from math import comb, factorial
from fractions import Fraction

def cycle_count(P):
    unseen=set(range(len(P))); out=0
    while unseen:
        j=min(unseen);out+=1
        while j in unseen:unseen.remove(j);j=P[j]
    return out

def psi(a):
    t=len(a); O=list(a)+[t]; E=[0]+[x+1 for x in a]
    inv=[0]*(t+1)
    for i,x in enumerate(E):inv[x]=i
    return [inv[x] for x in O]

def stirling(n):
    S=[1]
    for i in range(n):
        S=[0]+[S[j-1]+i*(S[j] if j<len(S) else 0) for j in range(1,len(S)+1)]
    return S

def main():
    n=0
    for t in range(1,9):
        hist=Counter(cycle_count(psi(a)) for a in permutations(range(t)))
        N=t+1; S=stirling(N+1)
        expect={j:S[j]//comb(N+1,2) for j in range(1,N+1) if (j-N)%2==0}
        assert all(S[j]%comb(N+1,2)==0 for j in expect)
        assert hist==expect
        assert hist.get(1,0)==(2*factorial(t)//(t+2) if t%2==0 else 0)
        assert Fexp(hist)==sum(Fraction(1,j) for j in range(1,N+2))-Fraction((-1)**(N+1),(N+1)*N)
        n+=factorial(t)
    for t in range(2,500,2):
        a=list(reversed(range(t)))
        p=psi(a); L=[0]
        while p[L[-1]]:L.append(p[L[-1]])
        assert L==list(range(0,t+1,2))+list(range(1,t,2))
    print(f'{n} exact synchronized permutations; 249 reversal sizes; full Stirling laws and expectations')
def Fexp(h):
    return Fraction(sum(k*v for k,v in h.items()),sum(h.values()))
if __name__=='__main__':main()
