#!/usr/bin/env python3
"""Independent dense-matrix replay of the literal length-46 and class-seven witnesses."""
import sys
P=251
N=8
I=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
Z=tuple(tuple(0 for _ in range(N)) for _ in range(N))
def times(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(N))%P
                       for j in range(N)) for i in range(N))
def inverse(a):
    n=tuple(tuple((a[i][j]-I[i][j])%P for j in range(N)) for i in range(N))
    out=I
    s=I
    for k in range(1,N):
        s=times(s,n)
        out=tuple(tuple((out[i][j]+(-1)**k*s[i][j])%P for j in range(N))
                  for i in range(N))
    assert times(s,n)==Z
    assert times(a,out)==times(out,a)==I
    return out
def gen(weights):
    return tuple(tuple(I[i][j]+(weights[i] if j==i+1 else 0)
                       for j in range(N)) for i in range(N))
a=gen([1]*7)
b=gen([3,5,11,17,37,67,101])
g=(I,a,b)
gi=tuple(map(inverse,g))
def decode(n,depth):
    u=[n>>(depth-1)]
    for j in range(depth-2,-1,-1):
        u.append((u[-1]+1+((n>>j)&1))%3)
    return tuple(u)
def walk(w):
    cur=(0,I)
    out=[cur]
    for c in w:
        side, x=cur
        cur=(1-side,times(x,(gi if side else g)[c]))
        out.append(cur)
    return out
def comm(a,b):
    return times(times(times(a,b),inverse(a)),inverse(b))
def main():
    x,y=map(int,sys.argv[1:]) if len(sys.argv)>1 else (4129823,4323264)
    u,v=decode(x,23),decode(y,23)
    assert u[0]!=v[0] and u[-1]!=v[-1]
    w=u+v[::-1]
    seq=walk(w)
    assert len(seq)==47 and seq[-1]==seq[0] and len(set(seq[:-1]))==46
    print('C46', ''.join(map(str,w)))
    # Borrowed W1 from Brian's PR #66; not a new universal word.
    w64=tuple(map(int, "0101201021021210212102120120101201212012010210102101021021201212"))
    s64=walk(w64)
    assert len(s64)==65 and s64[-1]==s64[0] and len(set(s64[:-1]))==64
    print('C64', ''.join(map(str,w64)))
    c=b
    for _ in range(6):
        c=comm(a,c)
    nonzero=[(i,j,c[i][j]) for i in range(N) for j in range(i+1,N) if c[i][j]]
    assert nonzero==[(0,7,52)], nonzero
    print('weight-seven commutator:', nonzero)
if __name__=='__main__':
    main()
