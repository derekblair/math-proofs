import sys, hashlib
data=sys.stdin.buffer.read()
assert hashlib.sha256(data).hexdigest()=="18f2473a8e76b4bf690504e6f5f07e8f924885cde70ba3a382235449414092ff"
rows=data.decode().splitlines()
assert len(rows)==50000
known={2:2,3:5,4:14,5:51,6:267,7:2328,8:56092,9:10494213,10:49487367289}
def E(m):
    z=(-3,-2,-1)[m%3]; r,d=(2*m+z)//3,(m-z)//3
    return (r*r*d+r*d)//2-d*d-r*r
for m in range(2,14):
    bound=known.get(m,1<<E(m) if m>=6 else 0)
    entries=[(int(rows[n-1]),n) for n in range(3,2**m+1,2)]
    value,n=max(entries)
    assert len(entries)==2**(m-1)-1 and value<bound
    print(m,n,value)
print("ODD-LOW-2-13-PINNED-TABLE-PASS")
