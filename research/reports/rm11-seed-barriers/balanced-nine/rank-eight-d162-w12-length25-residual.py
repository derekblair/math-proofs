from math import comb

def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,i,k):return sum((-1)**x*C(k,x)*C(n-k,i-x) for x in range(i+1))

# Candidate length-25 code with 31 size-nine directions:
# A_9=A_16=31, A_10=A_15=140, A_11=A_14=84.
weights=(0,9,10,11,14,15,16,25)
pairs={}
for i in weights:
 for j in weights:
    if i<=j and j-i<=9 and (i+j-9)%2==0:
        b=(i+j-9)//2
        if 0<=b<=16:pairs.setdefault(b,[]).append((i,j))
assert pairs=={0:[(0,9)],5:[(9,10)],6:[(10,11)],7:[(9,14)],8:[(9,16),(10,15),(11,14)],9:[(11,16)],10:[(14,15)],11:[(15,16)],16:[(16,25)]}

rows=[]
for x in range(31):
 for y in range(85):
    z=448-9*x-4*y
    d=254-2*(x+y+z)
    if min(z,d,30-x-z,140-x-y,84-y-z)>=0:
        rows.append((x,y,z,d))
assert len(rows)==30
keep=[]
for x,y,z,d in rows:
    t=K(16,4,0)+K(16,4,16)+2*(x*K(16,4,5)+y*K(16,4,6)+z*K(16,4,7))+d*K(16,4,8)
    if t>=0 and t%256==0:keep.append((x,y,z,d))
assert not keep
print("30 residual second-moment vectors, zero after dual weight four")
