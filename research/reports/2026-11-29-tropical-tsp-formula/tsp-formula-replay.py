from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
from random import Random

def optimal_cost(limit):
    H=[0]*(limit+1)
    split=[0]*(limit+1)
    H[1]=1
    for d in range(2,limit+1):
        H[d],split[d]=min((p*comb(d-1,p)*(H[p]+H[d-p]),p)
                          for p in range(1,d))
    return H,split

def optimal_weighted(limit,a,b,c):
    K=[0]*(limit+1)
    split=[0]*(limit+1)
    K[1]=a+c
    for d in range(2,limit+1):
        K[d],split[d]=min((p*comb(d-1,p)*(K[p]+K[d-p]+b-c),p)
                          for p in range(1,d))
    return K,split

def cost(tree,a,b,c):
    kind,*parts=tree
    if kind=='arc':return a
    return sum(cost(t,a,b,c) for t in parts)+(b if kind=='plus' else c*(len(parts)-1))

def middle_choices(inner,p):
    for pivot in inner:
        rest=tuple(x for x in inner if x!=pivot)
        for left in combinations(rest,p-1):
            right=tuple(x for x in rest if x not in left)
            yield pivot,left,right

def path_expr(start,end,inner,split):
    d=len(inner)+1
    if d==1:return ('arc',start,end)
    p=split[d]
    return ('min',*[('plus',path_expr(start,j,L,split),path_expr(j,end,R,split))
                    for j,L,R in middle_choices(inner,p)])

def cycle_expr(n,split):
    p=split[n]
    return ('min',*[('plus',path_expr(0,j,L,split),path_expr(j,0,R,split))
                    for j,L,R in middle_choices(tuple(range(1,n)),p)])

def evaluate(tree,w):
    kind,*a=tree
    if kind=='arc':return w[a[0]][a[1]]
    if kind=='min':return min(evaluate(t,w) for t in a)
    return sum(evaluate(t,w) for t in a)

def leaves(tree):
    return 1 if tree[0]=='arc' else sum(leaves(t) for t in tree[1:])

def cycles(n):
    return [(0,*P,0) for P in permutations(range(1,n))]

def path_oracle(s,t,inner,w):
    return min(sum(w[a][b] for a,b in zip((s,*P),(*P,t)))
               for P in permutations(inner))

def main():
    H,split=optimal_cost(128)
    weights_cases=contexts=base_checks=0
    rng=Random(0x4d319)
    for n in range(2,8):
        form=cycle_expr(n,split)
        assert leaves(form)==H[n]
        x=path_expr(0,n-1,tuple(range(1,n-1)),split)
        assert leaves(x)==H[n-1]
        C=cycles(n)
        arcs=[frozenset(zip(c,c[1:])) for c in C]
        for trial in range(22):
            weights=[[rng.randrange(-5,6) if trial%2 else rng.randrange(3)
                      for b in range(n)] for a in range(n)]
            optimum=min(sum(weights[a][b] for a,b in S) for S in arcs)
            assert evaluate(form,weights)==optimum
            assert evaluate(x,weights)==path_oracle(0,n-1,tuple(range(1,n-1)),weights)
            metric=[[0 if a==b else 2+rng.randrange(3) for b in range(n)] for a in range(n)]
            assert all(metric[a][c]<=metric[a][b]+metric[b][c]
                       for a in range(n) for b in range(n) for c in range(n))
            assert evaluate(form,metric)==min(sum(metric[a][b] for a,b in S) for S in arcs)
            weights_cases+=3
        for trial in range(50):
            full=tuple(sorted(rng.choice(arcs)))
            d=rng.randrange(1,n+1)
            fixed=frozenset(rng.sample(full,n-d))
            assert sum(fixed<=S for S in arcs)==factorial(d-1)
            contexts+=1
    objective_checks=0
    for a,b,c in [(0,0,1),(0,1,0),(0,1,1),(1,0,3),(5,2,7),(1,4,0),(0,0,0)]:
        K,p=optimal_weighted(12,a,b,c)
        for d in range(2,8):
            assert cost(cycle_expr(d,p),a,b,c)==K[d]-c
            assert cost(path_expr(0,d,tuple(range(1,d)),p),a,b,c)==K[d]-c
            objective_checks+=2
    for d in range(26,129):
        for p in range(1,d//2+1):
            v=p*comb(d-1,p); q=d-p
            assert v>=4**p
            # Uniform sqrt(d)/8 ratio without rounding.
            assert (8*v)**2>=d*16**p
            assert v*factorial(p-1)*factorial(q-1)==factorial(d-1)
            base_checks+=1
    assert H[1:11]==[1,2,6,21,88,360,1620,5880,30520,110880]
    print(dict(formula_vs_permutation=weights_cases,contracted_contexts=contexts,
               exact_factor_checks=base_checks,weighted_objective_checks=objective_checks,first_ten=H[1:11]))

if __name__=='__main__':
    main()
