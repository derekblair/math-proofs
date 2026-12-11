from math import comb

def solve(n,low,cap,last):
    def K(j,a):
        return sum((-1)**x*comb(a,x)*comb(n-a,j-x) for x in range(max(0,j-(n-a)),min(j,a)+1))
    J=list(range(low,(n+1)//2))
    s={h:(n-2*h)**2-1 for h in J}
    M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
    found=[]
    def dfs(i,l,v,rem,remaining):
        if rem<0:return
        if i==len(J)-2:
            c,d=divmod(rem,s[J[i]])
            if d or c>l or (J[i]<=last and c>remaining):return
            x=v+[c,l-c]
            if all((z:=row[0]+sum(a*b for a,b in zip(row[1:],x)))>=0 and z%512==0 for row in M):
                found.append(x)
            return
        for a in range(1+min(l,rem//s[J[i]],remaining if J[i]<=last else l)):
            dfs(i+1,l-a,v+[a],rem-a*s[J[i]],remaining-a if J[i]<=last else remaining)
    dfs(0,255,[],256*n-n*n-255,cap)
    return found

V = solve(29, 9, 28, 11)
assert len(V) == 75
assert min(sum(v[:3]) for v in V) == 22
assert not solve(29, 9, 21, 11)
print("minimum short directions: 22; at least eight have at most one pair")
