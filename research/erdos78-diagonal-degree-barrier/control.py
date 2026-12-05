import random, math
R=random.Random(7804)

def submasks(m):
    s=m
    while True:
        yield s
        if not s:return
        s=(s-1)&m

def mobius(values,k):
    a=values[:]
    for j in range(k):
        b=1<<j
        for u in range(1<<k):
            if u&b:a[u]^=a[u^b]
    return a

def oldword(p,t):
    return p&((1<<t)-1)

cases=values=coeffs=forced=0
for m,t,d in [(7,0,2),(6,1,2),(8,2,2),(7,1,3),(8,2,3),(8,2,4),(8,2,5)]:
  k=2*t+2; comp=m-t
  polys=[u for u in range(1<<(2*m)) if u.bit_count()<=d]
  old=((1<<t)-1)*(1+(1<<m))
  for _ in range(8):
    P=[u for u in polys if u&~old and R.getrandbits(1)]
    C=[[] for _ in range(1<<k)]
    def F(x,y):
      z=x|(y<<m)
      return sum((z&u)==u for u in P)&1
    viable=[]
    for h in range(1<<comp):
      V=[]
      for T in range(1<<k):
        x=oldword(T,t)^((h<<t) if T&(1<<(2*t)) else 0)
        y=oldword(T>>t,t)^((h<<t) if T&(1<<(2*t+1)) else 0)
        V.append(F(x,y))
      M=mobius(V,k)
      assert any(V)==any(M)
      if not any(V):viable.append(h)
      for j,a in enumerate(M):C[j].append(a)
      values+=len(V)
    assert 0 in viable
    for j,ls in enumerate(C):
      mask=j&((1<<(2*t))-1); tags=j>> (2*t)
      supp=[s.bit_count() for s,b in enumerate(mobius(ls,comp)) if b]
      if not tags:assert not supp
      if supp:
        assert max(supp)<=d-mask.bit_count()
        assert mask.bit_count()+tags.bit_count()<=d
      coeffs+=1
    budget=sum((d-s)*(2+(s<=d-2))*math.comb(2*t,s) for s in range(d) if s<=2*t)
    if comp>budget:
      assert len(viable)%2==0 and len(viable)>1
      forced+=1
    cases+=1
print(f'{cases} random ANFs, {values} literal restriction evaluations, {coeffs} coefficient ANFs, {forced} even-zero forced controls')
