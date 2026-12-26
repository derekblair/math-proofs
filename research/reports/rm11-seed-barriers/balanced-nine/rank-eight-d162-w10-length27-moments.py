from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def check(n,J,cap):
    def K(j,a):return sum((-1)**i*C(a,i)*C(n-a,j-i) for i in range(j+1))
    M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
    s=[(n-2*j)**2-1 for j in J]
    out=[]
    def rec(i,a,left,rem):
        if rem<0:return
        if i==len(J)-2:
            if rem%s[i]:return
            c=rem//s[i];d=left-c
            if d>=0 and all((t:=v[0]+sum(x*y for x,y in zip(v[1:],a+[c,d])))>=0 and t%512==0 for v in M):
                out.append(a+[c,d])
            return
        lim=min(left,rem//s[i])
        if cap is not None and i<3:lim=min(lim,cap-sum(a))
        for j in range(lim+1):rec(i+1,a+[j],left-j,rem-j*s[i])
    rec(0,[],255,256*n-n*n-255)
    return out

V=check(27,(9,10,11,12,13),None)
assert len(V)==770
assert min(v[0]+v[1] for v in V)==48
assert check(27,(11,12,13),None)==[]
print("770 enumerators; at least 48 weight-9 or weight-10 directions")
