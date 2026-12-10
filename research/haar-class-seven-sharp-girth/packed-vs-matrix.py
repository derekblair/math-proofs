"""Independent explicit affine basis check for both packed port directions."""
P,N=251,8
coords=[(i,j) for i in range(N) for j in range(i+1,N)]
W=[(0,)*7,(1,)*7,(3,5,11,17,37,67,101)]
def slot(i,j): return i*(15-i)//2+j-i-1
assert [slot(i,j) for i,j in coords]==list(range(28))

def mat(v):
    return [[int(i==j) if j<=i else v[slot(i,j)] for j in range(N)] for i in range(N)]

def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(N))%P for j in range(N)] for i in range(N)]

def packed(v,w,pos):
    q=v[:]
    for i,j in coords:
        source=v if pos else q
        prev=1 if j==i+1 else source[slot(i,j-1)]
        q[slot(i,j)] = (v[slot(i,j)]+(1 if pos else -1)*prev*w[j-1])%P
    return q

I=mat([0]*28)
samples=[[0]*28]+[[int(i==k) for i in range(28)] for k in range(28)]
comparisons=0
for w in W:
    plus=[[int(i==j)+(w[i] if j==i+1 else 0) for j in range(N)] for i in range(N)]
    s=[[int(j==i+1)*w[i] if i<N-1 else 0 for j in range(N)] for i in range(N)]
    minus=[[int(i==j) for j in range(N)] for i in range(N)]
    e=I
    for k in range(1,N):
        e=mul(e,s)
        minus=[[(minus[i][j]+(-1 if k%2 else 1)*e[i][j])%P for j in range(N)] for i in range(N)]
    assert mul(plus,minus)==I==mul(minus,plus)
    for pos,port in [(True,plus),(False,minus)]:
        for v in samples:
            a,b=mat(packed(v,w,pos)),mul(mat(v),port)
            assert a==b
            comparisons+=1
        # Packed updates use only fixed scalar multipliers and addition of
        # old/new coordinates, so both sides are affine on all of F_251^28.
assert comparisons==174
print("affine basis comparisons=174; matrix entries compared=11136; inverse checks=6; PASS")
