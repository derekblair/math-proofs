from itertools import permutations

P=5
I=tuple(range(3))
s=(1,0,2)
t=(1,2,0)
Id=((I,I),)*P
E=(Id,0)

def pm(a,b):return tuple(a[i] for i in b)
def pi(a):return tuple(a.index(i) for i in I)
def Bmul(a,b):return tuple(pm(x,y) for x,y in zip(a,b))
def Binv(a):return tuple(pi(x) for x in a)
def mul(a,b):
    (u,i),(v,j)=a,b
    return tuple(Bmul(u[k],v[(k-i)%P]) for k in range(P)),(i+j)%P
def inv(a):
    u,i=a
    return tuple(Binv(u[(k+i)%P]) for k in range(P)),(-i)%P
def pow(a,n):
    out=E
    for _ in range(n):out=mul(out,a)
    return out
def comm(a,b):return mul(mul(a,b),mul(inv(a),inv(b)))
def conj(a,b):return mul(mul(a,b),inv(a))
def lamp(i,a,shift=0):
    L=list(Id);L[i]=a
    return tuple(L),shift

x=lamp(0,(t,s),1)
y=lamp(0,(s,t))
a=inv(pow(y,2))
c=mul(inv(y),conj(x,y))
assert comm(y,conj(x,y))==E and comm(a,c)==E and len({E,a,c})==3
u=comm(pow(x,P),y)
f=comm(y,u)
assert u[0][0][0]!=I and u[0][0][1]!=I
assert f[0][0][0]!=I and f[0][0][1]==I
assert pow(y,2) in {mul(pow(u,i),pow(f,j)) for i in range(3) for j in range(3)}

# Explicit independent actual graph replay over the wreath group.
# 0=L(0,0),1=R(0,0),2=L(0,1),3=R(0,1);
# 4=R(1,0),5=L(1,1),6=R(1,1). Chart 7 unused.
V=[0,1,2,3,0,4,5,6,2,1,0,3,2,6,5,4,0]
D={(0,1):0,(1,2):2,(2,3):0,(3,0):2,(0,4):1,(4,5):2,(5,6):0,(2,6):1}
M=[E,x,y];word=[];shore=0;g=E;seen=set()
for i,j in zip(V,V[1:]):
    assert (shore,g) not in seen
    seen.add((shore,g))
    color=D.get((i,j),D.get((j,i))); assert color is not None
    word.append(str(color))
    g=mul(g,M[color] if shore==0 else inv(M[color]))
    shore=1-shore
assert (shore,g)==(0,E) and len(seen)==16
print("PASS exact wreath C16",''.join(word),"; nonzero local gains, pure odd derived lamps")

# Universal symbolic telescope check, no finite model assumptions.
J={(3,0):(1,0),(2,6):(0,1)}
D={};u=v=0
for i,j in zip(V,V[1:]):
    D.setdefault(i,[]).append((u,v))
    z=J.get((i,j),tuple(-w for w in J.get((j,i),(0,0))))
    u+=z[0];v+=z[1]
assert (u,v)==(0,0)
diffs=set()
for vals in D.values():
    for i,(a,b) in enumerate(vals):
        for c,d in vals[:i]:
            z=(a-c,b-d);diffs.add(max(z,tuple(-w for w in z)))
assert diffs=={(1,0),(0,1),(1,-1)}
print("PASS universal exact collision differences a,c,a−c")

