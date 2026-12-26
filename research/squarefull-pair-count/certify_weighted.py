#!/usr/bin/env python3
"""Exact rational dyadic square coverage for squarefull-pair exponents."""
from fractions import Fraction as F
from collections import Counter
import sys

theta=F(17,100)
def T(s):return 1-F(3,2)*s
def M(s):return F(9,8)*s*T(s)
def U(a):return (1-3*a)/2
PROFILES = [(2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (3, 3)]
FX = {(2, 3, 2, 2): 8, (2, 3, 2, 3): 12, (2, 3, 3, 2): 11, (2, 3, 2, 4): 14, (2, 3, 4, 2): 14, (2, 3, 3, 3): 15, (3, 2, 2, 2): 10, (3, 2, 2, 3): 11, (3, 2, 3, 2): 12, (3, 2, 2, 4): 16, (3, 2, 4, 2): 14, (3, 2, 3, 3): 15}
def upper(a,A,b,B):
    s,S=a+b,A+B
    t,tt=T(S),T(s)
    mm=min(M(s),M(S))
    MM=F(3,16) if s<=F(1,3)<=S else max(M(s),M(S))
    u,v=U(a),U(b)
    f={
      'Pell':S,
      'Thue':tt,
      'H1':B+u+max(0,A-3*b)/2,
      'H2':A+v+max(0,B-3*a)/2,
      'Mordell 1':(1+theta)*A+v,
      'Mordell 2':(1+theta)*B+u,
    }
    if min(a,b)>=F(1,1000) and min(s,t)>=F(1,10):
        f['Reuss']=min(max((S+MM)/2,A,B),max((tt+MM)/2,u,v))
    if min(a,b)>=F(1,100) and min(s,t)>=F(1,10):
        L=max((S-mm)/2,A-mm,B-mm)
        Z=max((tt-mm)/2,u-mm,v-mm)
        f['Plymesser']=max(MM,MM+F(3,10)*L+F(1,5)*Z)
        p,q=3,2
        mixed=[(p*L+q*Z)/16]
        for alpha,beta in PROFILES:
            d=q*alpha+p*beta
            gx=min(F(1,2),F(d-FX[p,q,alpha,beta],d))
            gy=min(F(1,2),F(d-FX[q,p,beta,alpha],d))
            mixed.append((p*(1-2*gx)*L+q*(1-2*gy)*Z+
                p*gx*(S-mm)+q*gy*(tt-mm))/d)
        f['Weighted']=MM+max(0,*mixed)
    return f

def test(goal):
    todo=[(F(0),F(1,3),F(0),F(1,3),0)]
    nodes=0; counts=Counter();depth=0; max_sc=F(0)
    while todo:
        a,A,b,B,d=todo.pop()
        nodes+=1;depth=max(depth,d)
        f=upper(a,A,b,B)
        p=min(f,key=f.__getitem__)
        if f[p]<=goal:
            counts[p]+=1
            max_sc=max(max_sc,f[p])
            continue
        if d>=45:
            print('NOT CERTIFIED',goal,'at',(a,A,b,B), 'bound', f[p],p,nodes)
            return
        if A-a>=B-b:
            m=(A+a)/2
            todo.extend([(m,A,b,B,d+1),(a,m,b,B,d+1)])
        else:
            m=(B+b)/2
            todo.extend([(a,A,m,B,d+1),(a,A,b,m,d+1)])
    print('CERTIFIED',goal,nodes,depth,dict(counts),'worst',max_sc)

if __name__=='__main__':
    for v in sys.argv[1:]:test(F(v))
