#!/usr/bin/env python3
"""Exact row-coefficient replay for PENTAGON-ROOTED-EXCLUSIONS.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import lcm

HOSTS=(6705664,33100288,49918464,62087168,107688448,208032256)
C=F(253,10000)
PROFILE={(1<<((r-1)%5)) | (1<<((r+1)%5)):r for r in range(5)}
SEL=(F(1),F(0),F(1),F(0),F(1,2))

def unpack(g):
    def edge(i,j):
        a,b=sorted((i,j))
        return g>>(b*(b-1)//2+a)&1
    for p in permutations(range(8)):
        if any(edge(p[i],p[j]) != (j-i in (1,4))
               for i in range(5) for j in range(i+1,5)):
            continue
        a,b,d=(sum(edge(p[x],p[j])<<j for j in range(5)) for x in (5,6,7))
        yield a,b,d,edge(p[5],p[6])

def code(mask):
    return PROFILE.get(mask,-1)

def sel(mask):
    a=code(mask)
    return SEL[a] if a>=0 else F(0)

def direct(a,b,e,t):
    x,y=sel(a),sel(b)
    lip=F(e,2)*x*y-C+(F(1,2)-(x+y)/2+(x-F(1,2))*(y-F(1,2))/(2*t)+t/2)/4
    A,B=int(code(a)>=0),int(code(b)>=0)
    k=A*B
    structural=F(k,50)+F(A*(1-B)+B*(1-A),10)+F(3,10*t)*(k*(a==b)-F(k,5))+t*F((1-A)*(1-B),4)-C
    return lip,structural

def integer_parts(a,b,e,t):
    x,y=int(4*sel(a)),int(4*sel(b))
    lip_coeff=(F(1,32),F(1,8)+t/8-C,-F(1,32),1/(128*t))
    lip_term=(e*x*y,1,x+y,(x-2)*(y-2))
    A,B=int(code(a)>=0),int(code(b)>=0)
    structural_coeff=(F(1,50)-F(3,50)/t,F(1,10),F(3,10)/t,t/4,-C)
    structural_term=(A*B,A+B-2*A*B,A*B*(a==b),(1-A)*(1-B),1)
    vals=[]
    for coeff,term in ((lip_coeff,lip_term),(structural_coeff,structural_term)):
        n=lcm(*(x.denominator for x in coeff))
        vals.append(F(sum(int(n*x)*y for x,y in zip(coeff,term)),n))
    return tuple(vals)

def check():
    for g in HOSTS:
        words=list(unpack(g))
        assert words
        table=Counter(words)
        for t in (F(1,8),F(1,2)):
            for filter_good in (False,True):
                left=[F(0),F(0)]
                right=[F(0),F(0)]
                for a,b,d,e in words:
                    if filter_good and code(d)<0:
                        continue
                    for i,x in enumerate(direct(a,b,e,t)):
                        left[i]+=x
                for (a,b,d,e),count in table.items():
                    if filter_good and code(d)<0:
                        continue
                    for i,x in enumerate(integer_parts(a,b,e,t)):
                        right[i]+=count*x
                assert left==right,(g,t,filter_good)
    assert F(1,50)-C+F(1,640)==F(-299,80000)
    for t in (F(1,8),F(1,6),F(1,4),F(1,3),F(1,2)):
        assert F(1,50)-F(1,5)+t/4<0
        for g in (F(0),F(1,2)):
            assert g*g/50+g*(1-g)/5+t*(1-g)**2/4>C
    print("48 exact aggregate checks; six order-eight hosts, two t values, two profile filters, both formulas.")

if __name__=="__main__":
    check()
