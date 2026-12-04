from itertools import combinations
from random import Random
r=Random(891343)
out=[0]*6
for n in range(1,10):
  for _ in range(360):
    m=n+r.randrange(2,12); # last n vertices are the canonical terminal keys
    paid=[]; free=[]; incoming=set()
    for a in range(m-n):
      for b in range(a+1,m):
        if r.randrange(10)>2: continue
        if b not in incoming and r.randrange(3)>0:
          incoming.add(b); free.append((a,b))
        else: paid.append((a,b))
    def reaches(edges):
      F=[0]*m
      for i in range(n):F[m-n+i]=1<<i
      for a,b in sorted(edges,reverse=True):F[a]|=F[b]
      return F
    E=reaches(free+paid); C=reaches(free)
    labels={E[b] for a,b in paid if E[b]}
    for mask in sorted(range(1<<n),key=int.bit_count):
      if all(mask&z for z in labels):break
    tau=mask.bit_count()
    assert tau<=len(paid)
    u=((1<<n)-1)^mask
    family={c&u for c in C}
    large={l for l in family if l.bit_count()>=2}
    mins={l for l in large if not any(z!=l and z&l==z for z in large)}
    for a,b in combinations(mins,2): assert a&b==0
    s=u
    for block in mins:s^=block&-block
    lbs=(n-tau+1)//2
    assert s.bit_count()>=lbs
    for e,c in zip(E,C):
      if e&~u==0: assert e==c
      if e&~s==0: assert e.bit_count()<=1
    out[0]+=1;out[1]+=len(paid);out[2]+=sum((e&~u)==0 for e in E)
    out[3]+=sum((e&~s)==0 for e in E);out[4]+=s.bit_count()>lbs
    out[5]+=len(labels)>tau
print('graphs, paid records, free-only checks, singleton checks, strict widths, overlapping targets:',out)
