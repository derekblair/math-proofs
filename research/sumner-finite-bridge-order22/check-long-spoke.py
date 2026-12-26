from math import comb
checks=0
for r in range(3,25):
    for S in range(r,r+35):
        D=S+(r+1)//2+2
        N=2*D+r-1; n=S+r+3
        assert N==2*n-(3 if r%2==0 else 2)
        assert (N-1)//2>=r+2
        assert 2*r*(D-2)>2*D-2
        for h in range(r,N):
            m=N-h
            cross=h*m-m*(D-1)+comb(m,2)
            assert 2*cross==m*(h+r)
            checks+=1
        for k in range(1,r+1):
            for b in range(S if k==r else k,S-r+k+1):
                gap=k*D-1-k*(b-1)-comb(k,2)-k*(r-k)-3*k
                assert 2*gap>=k*(r+1-k)-2>=r-2>0
                checks+=1
r=4; q=(9,2,2,2); y=5; n=22
A=[[] for _ in range(n)]
def arc(u,v): # Store the reversal of the theorem orientation.
    A[u].append((v,-1));A[v].append((u,1))
arc(0,y);arc(y,4)
a=6
for c,k in enumerate(q):
    if c:arc(c,4)
    for _ in range(k):
        arc(c,a);a+=1
arc(a,0)
def code(v,p=-1):
    return '('+''.join(sorted(('-+'[(s+1)//2])+code(w,v) for w,s in A[v] if w!=p))+')'
assert a+1==n
assert code(0)=='(+()-()-()-()-()-()-()-()-()-()-(-(+(-()-())+(-()-())+(-()-()))))'
print(checks,'bounded Hall/crossing controls; exact width-eight order-22 long-spoke key confirmed.')
q=(9,2,2,3);A=[[] for _ in range(22)];a=5
for c,k in enumerate(q):
    arc(c,4)
    for _ in range(k):
        arc(c,a);a+=1
arc(a,0)
assert a+1==22
assert code(0)=='(+()-()-()-()-()-()-()-()-()-()-(+(-()-())+(-()-())+(-()-()-())))'
print('Other width-eight order-22 literal also matches the ordinary private-inleaf windmill (9,2,2,3).')
