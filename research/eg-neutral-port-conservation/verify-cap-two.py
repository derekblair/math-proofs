"""Exact rational cap, valid for all b and chi and 0 <= T <= 2."""
from fractions import Fraction as Q
from pathlib import Path
from model import build
import json
F,Y,labels,A,B,C,H,w=build(10,'N')
assert B[:4]==[3,0,0,1] and all(x==0 for x in B[4:])
assert [r[-1] for r in A]==[0,-6]+[0]*(len(A)-2)
assert all(r[-1]==0 for r in C)
for r in A+C:r[-1]=0
A.append([x[3] for x in F]+[0]*len(Y)+[0,0,0,1,0,0])
C.append([0]*(len(F)+len(Y))+[-2,0,0,1,0,0]);H.append(0)
zero=[(i<len(F) and F[i][3]>2) or (len(F)<=i<len(F)+len(Y) and any(f[3]>2 for f in Y[i-len(F)][1])) for i in range(len(w))]
weights={}
for i,p,q in json.loads(Path(__file__).with_name('CAP-11-2.json').read_text()):
 assert type(i) is type(p) is type(q) is int
 assert 0<=i<len(A)+len(C) and i not in weights and q>0
 weights[i]=Q(p,q)
assert all(x<=0 for i,x in weights.items() if i>=len(A))
rows=[(x,(A+C)[i]) for i,x in weights.items()]
assert all(sum(x*r[j] for x,r in rows)<=v for j,v in enumerate(w) if not zero[j])
b_rhs=B+[0]+H
chi_rhs=[0,6]+[0]*(len(A)+len(C)-2)
t_rhs=[0]*(len(A)-1)+[3]+[0]*len(C)
coeff=[-sum(x*rhs[i] for i,x in weights.items())/3 for rhs in (b_rhs,chi_rhs,t_rhs)]
cap=11*coeff[0]+coeff[1]+2*coeff[2]
assert cap==Q(4465412,167241)
print('N <= (%s) b + (%s) chi + (%s) T, for 0 <= T <= 2' % tuple(coeff))
print('projective b=11,T=2: N <=',cap,'hence even N <= 26; dual coefficients:',len(rows))
