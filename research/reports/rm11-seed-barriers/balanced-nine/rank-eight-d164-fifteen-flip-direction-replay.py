from math import comb
def C(a,b):
    return comb(a,b) if 0<=b<=a else 0
def K(r,w):
    return sum((-1)**i*C(w,i)*C(19-w,r-i) for i in range(r+1))
J=(6,7,8,9)
M=[[K(r,0)+K(r,19),*[2*K(r,j) for j in J]] for r in range(0,20,2)]
seen=0
out=[]
for a in range(256):
    for b in range(256-a):
        x=256*19-19**2-255-48*a-24*b
        if x<0 or x%8:
            continue
        c=x//8
        d=255-a-b-c
        if d<0:
            continue
        v=(a,b,c,d);seen+=1
        if all((p:=q[0]+sum(x*y for x,y in zip(q[1:],v)))>=0 and p%512==0 for q in M):
            out.append(v)
assert seen==4118 and len(out)==23 and min(x[0] for x in out)==32
print("19-point affine code: at least 32 directions have smaller side six.")
