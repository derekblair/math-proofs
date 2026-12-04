from itertools import combinations, product
from collections import Counter, defaultdict
from math import prod

def suffix(A):
    out = [0]
    while A:
        out.append(A); A &= A-1
    return frozenset(out)

def edges(g,s):
    return g*s*(s+1)**(g-1)-g if s else 0

def laminar(g, full, fam):
    s=full.bit_count()
    total=edges(g,s)-(s+1)**g+2
    for J in fam-{full}:
        P=min((P for P in fam if P!=J and J&P==J),key=int.bit_count)
        tail=max(S.bit_count() for S in suffix(P) if S&J==S)
        total += edges(g,J.bit_count())-edges(g,tail)
    return total

def exact_dp(full,fam,g):
    assert full in fam and full
    assert all((A&B) in fam or not(A&B) for A in fam for B in fam)
    S=list(map(suffix,sorted(fam)))
    universe=sorted(set.union(*map(set,S)))
    m=len(S); all_bits=(1<<m)-1
    membership={X:sum(1<<i for i,C in enumerate(S) if X in C) for X in universe}
    local=Counter()
    for X in universe:
        for Y in universe:
            if X&Y!=Y: continue
            cnt=tuple(min(3,sum(Z&X==Z and Z&Y==Y for Z in C)) for C in S)
            local[(membership[X],membership[Y],bool(Y),X!=Y,cnt)]+=1
    table={(all_bits,all_bits,False,False,(1,)*m):1}
    for _ in range(g):
        nex=defaultdict(int)
        for (a,b,c,d,p),v in table.items():
            for (aa,bb,cc,dd,q),w in local.items():
                a2=a&aa; b2=b&bb
                if a2 and b2:
                    nex[(a2,b2,c or cc,d or dd,tuple(min(3,x*y) for x,y in zip(p,q)))]+=v*w
        table=nex
    V=E=0
    for (a,b,yn,diff,p),v in table.items():
        if not yn:continue
        if not diff:
            V+=v
            continue
        if all(c<=((a>>i)&1)+((b>>i)&1) for i,c in enumerate(p)):
            E+=v
    return V,E,E-V+1

def brute(full,fam,g):
    space=set.union(*(set(product(suffix(s),repeat=g)) for s in fam)); dead=(0,)*g
    state=list(space-{dead})
    def inc(Y,X):return all(y&x==y for x,y in zip(X,Y))
    down=[0]*len(state);up=[0]*len(state)
    for i,X in enumerate(state):
        for j,Y in enumerate(state):
            if i!=j and inc(Y,X):
                down[i]|=1<<j;up[j]|=1<<i
    n=0
    for w in down:
        rem=w
        while rem:
            b=rem&-rem; rem^=b
            if not (w & up[b.bit_length()-1]): n+=1
    return len(state),n,n-len(state)+1

def is_laminar(fam):
    return all(A&B in (0,A,B) for A,B in combinations(fam,2))

def augment(xs):
    xs=set(xs)
    while True:
        y={A&B for A in xs for B in xs if A&B}
        if y<=xs:return xs
        xs|=y

def main():
    checks=0; laminar_checks=0; shape_checks=0; monotone=0
    for r,gmax in ((2,4),(3,3),(4,2)):
        F=(1<<r)-1
        for bits in range(1<<(F-1)):
            fam={F,*[x for x in range(1,F) if bits>>(x-1)&1]}
            if any(A&B not in fam and A&B for A in fam for B in fam):continue
            seq=[]
            for g in range(1,gmax+1):
                want=brute(F,fam,g); got=exact_dp(F,fam,g)
                assert got==want,(r,fam,g,got,want)
                checks+=1
                seq.append(got[2])
                if is_laminar(fam):
                    assert want[2]==laminar(g,F,fam)
                    laminar_checks+=1
            for x,y,z in zip(seq,seq[1:],seq[2:]):
                assert z-2*y+x>0
                shape_checks+=1
            if r<=3:
                for A in set(range(1,F))-fam:
                    ext=augment(fam|{A})
                    for g,w in enumerate(seq,1):
                        assert exact_dp(F,ext,g)[2]>=w
                        monotone+=1
                seq.append(got[2])
    print(f'PASS: {checks} literal overlap comparisons, {laminar_checks} laminar comparisons, {shape_checks} strict convexity checks, {monotone} mask extension monotonicity checks')
    r=31; full=(1<<r)-1
    parity=lambda n,c:sum(1<<j for j in range(r) if j%n==c)
    fam={full,*[parity(2,c) for c in range(2)],*[parity(4,c) for c in range(4)]}
    for g in range(1,4):
        print('laminar nested mod-2/mod-4',g,laminar(g,full,fam))
    # Deliberately nonlaminar example that demands an overlap state.
    r=12; F=(1<<r)-1
    A=sum(1<<j for j in range(r) if j%3!=0)
    B=sum(1<<j for j in range(r) if j%3!=1)
    fam=augment({F,A,B})
    for g in range(1,5):
        print('overlap: exclude residues 0 and 1 mod 3',g,exact_dp(F,fam,g))

if __name__=='__main__':main()
