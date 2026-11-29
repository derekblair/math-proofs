from random import Random
R=Random(627202)
def span(points):
    W={0}
    for x in points:
        if x not in W:W|={x^y for y in W}
    return W
def e(m,j):
    return 0 if j==m-1 else 1<<j
def active_even(m,S):
    if not S: return {0}
    i=min(S)
    return span(e(m,i)^e(m,j) for j in S)
def rec(m,t):
    N=1<<(m-1)
    if isinstance(t,int):
        return {e(m,t)}, {t}
    X,S=rec(m,t[0]);Y,T=rec(m,t[1])
    Z=set()
    for x in X:
        xp,xv=divmod(x,N)
        for y in Y:
            yp,yv=divmod(y,N)
            p,v=xv^yp^yv,xp^yv
            Z.add(p*N+v)
            Z.add(p*N+(v^p))
    base=min(Z)
    W=span(u^v for u in [*active_even(m,S)] for v in active_even(m,T))
    V=active_even(m,S|T)
    assert span(z^base for z in Z)=={p*N+v for p in W for v in V}
    p,v=divmod(base,N)
    assert any((v^e(m,x)) in W for x in S|T)
    if S&T:assert W==V
    else:assert W!=V and p not in W and p in V
    if len(Z)==len(W)*len(V)>2:
        assert any(x^(e(m,i)^e(m,j)) in Z and x^((e(m,i)^e(m,j))*N) in Z
                   for i in range(m) for j in range(i) for x in [base])
    return Z,S|T
def tree(m,k):
    if k==1:return R.randrange(m)
    z=R.randrange(1,k)
    return tree(m,z),tree(m,k-z)
for m in range(2,7):
    for _ in range(150): rec(m,tree(m,R.randrange(2,13)))
print("750 exact rooted profiles across 2–6 marks; all literal internal affine hulls, support partitions, and base classes PASS")
