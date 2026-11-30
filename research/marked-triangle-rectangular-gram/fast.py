"""Exact integer Strassen product with square power-of-two padding."""
CALLS=0

def plus(A,B,s=1):
    return [[x+s*y for x,y in zip(a,b)] for a,b in zip(A,B)]

def split(A):
    h=len(A)//2
    return [[row[:h] for row in A[:h]], [row[h:] for row in A[:h]],
            [row[:h] for row in A[h:]], [row[h:] for row in A[h:]]]

def rec(A,B):
    global CALLS
    n=len(A)
    if n<=2:
        return [[sum(A[i][k]*B[k][j] for k in range(n))
                 for j in range(n)] for i in range(n)]
    CALLS+=1
    a,b,c,d=split(A)
    e,f,g,h=split(B)
    m1=rec(plus(a,d),plus(e,h))
    m2=rec(plus(c,d),e)
    m3=rec(a,plus(f,h,-1))
    m4=rec(d,plus(g,e,-1))
    m5=rec(plus(a,b),h)
    m6=rec(plus(c,a,-1),plus(e,f))
    m7=rec(plus(b,d,-1),plus(g,h))
    X=plus(plus(plus(m1,m4),m5,-1),m7)
    Y=plus(m3,m5)
    Z=plus(m2,m4)
    W=plus(plus(plus(m1,m2,-1),m3),m6)
    return [a+b for a,b in zip(X,Y)]+[a+b for a,b in zip(Z,W)]

def multiply(A,B):
    if not A:return []
    nr,k,nc=len(A),len(A[0]),len(B[0])
    assert len(B)==k
    n=1<<(max(nr,k,nc)-1).bit_length()
    def pad(X):
        return [list(r)+[0]*(n-len(r)) for r in X]+[[0]*n for _ in range(n-len(X))]
    return [r[:nc] for r in rec(pad(A),pad(B))[:nr]]
