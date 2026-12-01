#!/usr/bin/env python3
"""Independent integer verification of all listed contact/word facts."""
from itertools import product
def ok(d,i):return all(not (d+i<=q<=d+2*i) for q in (8,16))
names={d:'PHB'[d-5] for d in (5,6,7)}
S={names[d]+str(i):(d,i) for d in (5,6,7) for i in range(d+1) if ok(d,i)}
assert set(S)==set('P0 P1 P4 P5 H0 H3 H4 B0 B2 B3 B4'.split())
def contact(A,B):
 d,i=S[A];e,j=S[B]
 return ''.join(str(a) for a in range(3)
                if a<=min(i,j) and 2-a<=min(d-i,e-j) and
                ok(d+e-2,i+j-a))
T={A:{B:contact(A,B) for B in S if contact(A,B)} for A in S}
table="""
P0 P1:0 H0:0 H3:0 B0:0 B2:0
P1 P0:0 P1:01 H0:0 H3:1 B0:0 B2:1
P4 B4:1
P5 B4:2
H0 P0:0 P1:0 H0:0 B0:0 B2:0
H3 P0:0 P1:1 H4:0 B3:0 B4:01
H4 H3:0 H4:01 B2:0 B3:01 B4:012
B0 P0:0 P1:0 H0:0 B0:0
B2 P0:0 P1:1 H0:0 H4:0 B3:0 B4:01
B3 H3:0 H4:01 B2:0 B3:01 B4:012
B4 P4:1 P5:2 H3:01 H4:012 B2:01 B3:012 B4:012
"""
assert T=={a:dict(v.split(':') for v in tail) for a,*tail in map(str.split,table.strip().splitlines())}
total=0
for f in ('P4','H3','B2','P1','P5'):
 d,k=S[f]
 available=set(''.join(T[f].values()))
 n=0
 for w in product((0,1),repeat=d):
  if sum(w)!=k:continue
  slots=[a+b for a,b in zip(w,w[1:]+w[:1])]
  if not set(map(str,slots))<=available:continue
  n+=1
  if f=='H3':assert slots==[1]*6
  if f in ('B2','P1'):
   assert all(slots[i-1]==slots[i]==1 for i,a in enumerate(w) if a)
  if f=='P5':assert slots==[2]*5
 assert n=={'P4':0,'H3':2,'B2':14,'P1':5,'P5':1}[f]
 total+=n
assert {b for b,a in T['H3'].items() if '1' in a}=={'P1','B4'}
assert {b for b,a in T['B2'].items() if '1' in a}=={'P1','B4'}
assert {b for b,a in T['P1'].items() if '1' in a}=={'P1','H3','B2'}
assert all(not contact(a,b) for a,b in product(('H3','B2'),repeat=2))
assert all(not contact(a,b) for a,b in product(('H4','B3','B4'),('P0','H0','B0')))
print(f'PASS {len(S)} face types, {sum(map(len,T.values()))} ordered contacts, {total} valid critical cyclic words')
