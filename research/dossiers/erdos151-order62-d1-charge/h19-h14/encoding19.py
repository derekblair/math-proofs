"""Finite Boolean encoding; no SAT solver dependencies."""
from support import J, point
from support19 import model19
from itertools import combinations, product
from math import comb

class Boolean:
 def __init__(self):
    self.n=1;self.cl=[(1,)];self.memo={}
 def var(self):
    self.n+=1
    return self.n
 def add(self,*xs):
    if 1 in xs:return
    S=set(xs)-{-1}
    if any(-x in S for x in S):return
    self.cl.append(tuple(sorted(S)))
 def ge(self,L,k):
    """Exact indicator for at least k true literals; signed repeats count."""
    if k<=0:return 1
    if k>len(L):return -1
    if k>(len(L)+1)//2:return -self.ge(tuple(-v for v in L),len(L)-k+1)
    L=tuple(sorted(L));K=(L,k)
    if K in self.memo:return self.memo[K]
    p=[1]+[-1]*k
    for i,x in enumerate(L):
     q=[1]
     for j in range(1,k+1):
      if j>i+1:q.append(-1);continue
      a,b=p[j],p[j-1]
      if a==1 or b==x==1:r=1
      elif a==-1 and (b==-1 or x==-1):r=-1
      elif a==-1 and b==1:r=x
      elif a==-1 and x==1:r=b
      elif b==-1 or x==-1:r=a
      else:
       r=self.var()
       self.add(-a,r);self.add(-b,-x,r);self.add(-r,a,b);self.add(-r,a,x)
      q.append(r)
     p=q
    self.memo[K]=p[k];return p[k]
 def row(self,D,bits,lo,hi):
    L=[];offset=0
    for j,a in sorted(D.items()):
     if a>=0:L.extend(bits[j]*a)
     else:
      L.extend(tuple(-v for v in bits[j])*(-a));offset+=a*len(bits[j])
    lo=int(lo)-offset;hi=int(hi)-offset
    t=len(L)
    if lo>0:
        if t>=lo and comb(t,t-lo+1)<=120:
            for row in combinations(L,t-lo+1):self.add(*row)
        else:self.add(self.ge(tuple(L),lo))
    if hi<t:
        if hi>=0 and comb(t,hi+1)<=120:
            for row in combinations(L,hi+1):self.add(*(-v for v in row))
        else:self.add(-self.ge(tuple(L),hi+1))
 def save(self,f):
    with open(f,'w') as h:
     h.write(f'p cnf {self.n} {len(self.cl)}\n')
     for r in self.cl:h.write(' '.join(map(str,r))+' 0\n')

def encoding(r,D,s):
    V,d,rows,lo,hi=model19(r,tuple(D),s)
    F=Boolean()
    # At most two copies of each triple by the A_u star cut on its
    # three owners, and only one quad by the global size-four count.
    bits=[tuple(F.var() for _ in range(2 if x[0]=='X' and len(x[1])==3 else 1)) for x in V]
    for x in bits:
     if len(x)==2:F.add(-x[1],x[0])
    per_owner={}
    for j,v in enumerate(V):
        if v[0]=='M':per_owner.setdefault(v[1],[]).append(j)
    for E,a,b in zip(rows,lo,hi):
        neg=[j for j,w in E.items() if w<0]
        if a==b==0 and neg and all(V[j][0]=='M' for j in neg):
            u=V[neg[0]][1]
            assert all(V[j][1]==u for j in neg) and all(V[j][0]=='X' and w==1 for j,w in E.items() if w>0)
            L=tuple(t for j,w in E.items() if w>0 for t in bits[j])
            # Exactly one mask profile is selected at u by its count row.
            # The extension bits are shared by all selected-profile values.
            for j in per_owner[u]:
                n=-E.get(j,0); x=bits[j][0]
                if n>0:F.add(-x,F.ge(L,n))
                F.add(-x,-F.ge(L,n+1))
        elif a==0 and b==33 and sorted(E.values())==[1,16,16]:
            j=next(j for j,v in E.items() if v==1)
            z0=[-bits[j][1]]+[-bits[t][0] for t,v in E.items() if v==16]
            F.add(*z0)
        else:F.row(E,bits,a,b)
    return F,V,bits,rows,lo,hi

def hall(r,D,s):
    F,V,bits,rows,lo,hi=encoding(r,D,s)
    for u in range(12):
        use={w:[] for w in range(12) if w!=u}
        for v,L in zip(V,bits):
            if v[0]=='D': H=v[1:]
            elif v[0]=='X': H=v[1]
            else: continue
            if u not in H: continue
            for lit in L:
                opts=[]
                for w in H:
                    if w==u: continue
                    p=F.var(); opts.append(p);use[w].append(p)
                    F.add(-p,lit)
                F.add(-lit,*opts)
        # Enough to choose at least one distinct representative per
        # selected column; if it chooses more, discard the extra ones.
        for L in use.values(): F.add(-F.ge(tuple(L),2))
    return F,V,bits,rows,lo,hi

