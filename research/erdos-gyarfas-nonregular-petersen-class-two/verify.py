import json
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path

def graph(name):
 if name[0]=='t':
  E=[];n=2
  for i,L in enumerate(map(int,name[1:].split(':'))):
   a=0
   for k in range(1,L):E.append((a,n,0,0));a=n;n+=1
   E.append((a,1,int(i==1),int(i==2)))
  return E
 if ':' in name:
  d,L,M=map(int,name[1:].split(':'));E=[];n=2
  for a,w,x,y in [(0,L,1,0),(1,M,0,1)]:
   b=a
   for _ in range(1,w):E.append((b,n,0,0));b=n;n+=1
   E.append((b,a,x,y))
  b=0
  for _ in range(1,d):E.append((b,n,0,0));b=n;n+=1
  E.append((b,1,0,0))
  return E
 if name=='ladder':
  return [(0,1,0,0),(1,2,0,0),(0,3,0,0),(1,4,0,0),(2,5,0,0),(3,4,1,0),(4,5,0,1)]
 E=[(0,1,0,0),(1,2,0,0),(2,3,0,0),(0,3,1,0),(4,5,0,0),(5,6,0,0),(6,7,0,0),(4,7,0,1)]
 return E+([(0,4,0,0)]if name=='barbell1' else [(0,8,0,0),(4,8,0,0)])

def mul(a,b):
 x,y,z=a;u,v,w=b
 return x+u,y+v,z+w+x*v

def inv(a):
 x,y,z=a;return -x,-y,-z+x*y

def packet(t):
 W=t['W'];E=graph(t['name']);B={}
 for a,b,x,y in E:B[a,b]=(x,y,0);B[b,a]=inv(B[a,b])
 P=[];x=(0,0,0)
 for i,a in enumerate(W):
  P.append((a,x))
  x=mul(x,B[a,W[(i+1)%len(W)]])
 return P,x

def groups(t,p=None):
 V,end=packet(t)
 G=defaultdict(set);Z=set()
 for (a,x),(b,y) in combinations(V,2):
  if a!=b:continue
  u=mul(y,inv(x))  # phase difference acting on the starting sheet
  d,e,h=u
  if d==e==0:
   Z.add(h);continue
  if p:
   d%=p;e%=p
   if d==e==0:G['null'].add(u);continue
   k=pow(d if d else e,-1,p)
   g=(d*k%p,e*k%p)
   esc=tuple(x%p for x in u)
  else:
   d0=gcd(d,e);s=1 if (d,e)>(0,0)else -1
   g=(s*d//d0,s*e//d0)
   esc=u if s==1 else inv(u)
  G[g].add(esc)
 return G,Z
from fractions import Fraction

def ratios(t,p):
 V,end=packet(t);E=defaultdict(lambda:defaultdict(set))
 for (a,x),(b,y) in combinations(V,2):
  if a!=b:continue
  d,e,h=mul(y,inv(x))
  if not (d or e):continue
  s=1 if (d,e)>(0,0) else -1
  k=s*gcd(d,e);v=(d//k,e//k)
  if p:
   u,w=(x%p for x in v);q=pow(u or w,-1,p)
   g=(u*q%p,w*q%p)
   e=((2*h-d*e)*pow((2*k)%p,-1,p))%p
  else:g=v;e=Fraction(2*h-d*e,2*k)
  E[g][v].add(e)
 return max((sum(map(len,z.values()))for z in E.values()),default=0)

def counts(t, p, modulus=None):
    V,close=packet(t)
    G=defaultdict(lambda:defaultdict(set))
    for (a,x),(b,y) in combinations(V,2):
        if a!=b:
            continue
        d,e,h=mul(y,inv(x))
        if d==e==0:
            assert h!=0 and (modulus is None or h%modulus)
            continue
        assert max(abs(d),abs(e))<=5
        k=(1 if (d,e)>(0,0) else -1)*gcd(d,e)
        u,v=(d//k)%p,(e//k)%p
        assert (u,v)!=(0,0) and k%p
        q=pow(u or v,-1,p)
        offset=Fraction(2*h-d*e,2*k) if modulus is None else (2*h-d*e)*pow((2*k)%modulus,-1,modulus)%modulus
        G[u*q%p,v*q%p][d//k,e//k].add(offset)
    return {s:sum(map(len,z.values()))for s,z in G.items()},close

def main():
    here=Path(__file__).resolve().parent
    def source(repo,local):
        p=here.parent/repo
        return p if p.is_file() else here.parent/local
    a=source('erdos-gyarfas-six-cubic-class-two-covers/shape-witnesses.json','shapes.json')
    b=source('erdos-gyarfas-all-class-two-ladder-covers/rank-two-witnesses.json','ladder.json')
    cases=json.loads(a.read_text())+json.loads(b.read_text())
    B=[r for r in cases if r['m']==0]
    assert len(B)==13
    for t in B:
        P,g=packet(t)
        assert len(t['W']) in (32,64) and g==(0,0,0)
        for (a,x),(b,y) in combinations(P,2):
            if a!=b:
                continue
            u,v,z=mul(y,inv(x))
            assert (u,v,z)!=(0,0,0) and max(abs(u),abs(v))<=5
            if not (u or v):assert 0<abs(z)<=5
        assert ratios(t,None)<=9
        for p in (11,13,17,19,23,29,31,37,41,43,47):
            assert max(counts(t,p,p)[0].values())<p
    u=next(r for r in B if r['name']=='t2:3:3')
    t3=next(r for r in cases if r['name']=='t2:3:3' and r['m']==3)
    assert ratios(u,None)==3
    for p in (5,7):
        assert max(counts(u,p,p)[0].values())<p
    assert max(counts(u,3,None)[0].values())==3
    g3,end=counts(t3,3,3)
    h3,_=counts(u,3,3)
    E=graph('t2:3:3')
    arms={}
    j=0
    for a,b,_,_ in E:
        arms[a,b]=arms[b,a]=j
        if b==1:j+=1
    for row in (u,t3):
        W=row['W']
        H=Counter(arms[a,W[(j+1)%len(W)]]for j,a in enumerate(W)if a in (0,1))
        assert H=={0:4,1:4,2:4}
    assert end==(0,0,-3)
    D={(0,1),(1,0),(1,1),(1,2)}
    assert all(min(g3.get(s,0),h3.get(s,0))<3 for s in D)
    print('13 generic words: slope/offset avoidance for every prime at least 11')
    print('Petersen T233: small odd prime branches 3, 5, 7 and higher 3-powers checked')

if __name__=='__main__':
    main()
