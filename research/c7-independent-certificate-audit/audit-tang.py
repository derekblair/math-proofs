"""Independently written integer evaluator for factored codebooks."""
import json, functools as f, itertools as it, math
from collections import defaultdict, Counter
Z=7**5
U=range(Z)
def digs(x):return [(x//7**j)%7 for j in range(5)]
def enc(d):return sum(v*7**j for j,v in enumerate(d))
def aut(x):
 a,b,c,d,e=digs(x)
 return enc(((2-b)%7,d,a,(2-c)%7,e))
@f.cache
def nb(x):
 return tuple(enc(y) for y in it.product(*(((v-1)%7,v,(v+1)%7) for v in digs(x))))
def bits(xs):
 z=0
 for i in xs:z|=1<<i
 return z
@f.cache
def nb_bits(x): return bits(nb(x))
def scan(z):
 while z:
  v=z&-z;yield v.bit_length()-1;z^=v
@f.cache
def expand(m):
 z=0
 for i in scan(m):z|=nb_bits(i)
 return z
class Atom:
 def __init__(self,S,w):
  self.w=w
  if w==1:self.rows={0:bits(S)}
  else:
   rows=defaultdict(int)
   for a,b in S:rows[a]|=1<<b
   self.rows=dict(rows)
  self.size=sum(s.bit_count() for s in self.rows.values())
 @f.cache
 def close(self,x):
  if self.w==1:return expand(self.rows[0])
  return functools_or(expand(self.rows[a]) for a in nb(x) if a in self.rows)
 @f.cache
 def auto(self):
  if self.w==1:return Atom((aut(a) for a in scan(self.rows[0])),1)
  return Atom(((aut(a),aut(b)) for a,bs in self.rows.items() for b in scan(bs)),2)
def functools_or(xs):
 a=0
 for x in xs:a|=x
 return a
def tx(L,R):return [a+b for a in L for b in R]
def atom(S,w=1):return [(Atom(S,w),)]
def count(X):return sum(math.prod(a.size for a in b) for b in X)
def transform(X):return [tuple(a.auto() for a in b) for b in X]
@f.cache
def classify(A,BS):
 out=Counter()
 for x,cord in A.rows.items():
  z={0:cord}
  for i,B in enumerate(BS):
   m=B.close(x)
   z2={}
   for b,cord in z.items():
    s=cord&m;t=cord^s
    if s:z2[b|(1<<i)]=s
    if t:z2[b]=t
   z=z2
  out.update({b:a.bit_count() for b,a in z.items()})
 return out
@f.cache
def outside_one(A,BB):
 if not BB:return math.prod(a.size for a in A)
 if not A:return 0
 AA=A[0]; BS=tuple(dict.fromkeys(b[0] for b in BB))
 ref=[(1<<BS.index(b[0]),b[1:]) for b in BB]
 s=0
 for m,c in classify(AA,BS).items():
  next=tuple(dict.fromkeys(b for flag,b in ref if m&flag))
  s+=c*outside_one(A[1:],next)
 return s
def outside(A,B):return sum(outside_one(a,tuple(B)) for a in A)
def bcat(A,B):
 for box in tx(A,B):
  a,b=box
  assert a.w==b.w==1
  for x in scan(a.rows[0]):
   for y in scan(b.rows[0]):yield x,y
def gao(L,R):
 B=lambda x,y:tx(L[x],R[y])
 return {'B':B('B','B')+B('H','h')+B('V','v')+B('h','V')+B('v','H'),
 'r':B('r','o')+B('o','r'),'H':B('H','o')+B('o','V'),'V':B('V','o')+B('o','H'),
 'o':B('o','o')+B('h','h')+B('h','v')+B('v','h')+B('v','v'),
 'h':B('h','o')+B('o','v'),'v':B('v','o')+B('o','h')}
def gaop(L,R):
 a,t,s,o,h,v=L;b,u,z,w,x,y=R
 return (a-t)*(b-u)+t*z+s*u,t*w+o*u,s*z,o*w+(h+v)*(x+y),h*w+o*y,v*w+o*x
def getp(D):
 b,t,o,h,v=[count(D[x]) for x in ('B','r','o','h','v')]
 return b+t,t,o+h+v,o,h,v
def swap(D):
 return {x:D[{'H':'V','V':'H','h':'v','v':'h'}.get(x,x)] for x in D}
def sigma(p):
 a,t,s,o,h,v=p;return a,t,s,o,v,h
def params(p):return p[2:]
def own(p):return p[2],p[2]-p[3]
def hp(L,R,J0,JH,JV):
 a,t,*_=gaop(L,R);_,_,_,o,h,v=R
 j0,o0,h0,v0=J0;b,x=JH;c,y=JV
 return a,t,j0*o+b*h+c*v,o0*o+x*h+y*v,h0*o+(c-y)*v,v0*o+(b-x)*h
D=json.load(open('base_c7.json'))
I=set(D['I0']);X=set(D['X']);H=set(D['PH']);V=set(D['PV']);r={a for a,b in D['private_pairs']}
def neighborhood(S):return set().union(*(set(nb(i)) for i in S))
assert all(not ((set(nb(x))&I)-{x}) for x in I)
assert all(not ((set(nb(x))&X)-{x}) for x in X)
assert all(set(nb(y))&I=={x} for x,y in D['private_pairs'])
assert H.isdisjoint(V) and all((x in H and y in V) or (y in H and x in V) for x,y in D['private_pairs'])
assert all(set(nb(x))&H=={x} for x in H) and all(set(nb(x))&V=={x} for x in V)
Xh=X&neighborhood(H);Xv=X&neighborhood(V)
assert not Xh&Xv
G5={k:atom(S) for k,S in {'B':I-r,'r':r,'H':H,'V':V,'o':X-Xh-Xv,'h':Xh,'v':Xv}.items()}
def compact(G):
 D={}
 for k,L in G.items():
  S=set()
  for a,b in L:
   assert a.w==b.w==1
   S.update((x,y) for x in scan(a.rows[0]) for y in scan(b.rows[0]))
  D[k]=atom(S,2)
 return D
G10=compact(gao(G5,G5));G10A=compact(gao(swap(G5),G5));G10D=compact(gao(G5,swap(G5)))
def payload(X):
 return set((a,b) for (x,) in X for a,bs in x.rows.items() for b in scan(bs))
i2=payload(G10['B']+G10['r']);o2=G10['o'][0][0]
orig={(aut(x),aut(y)) for x,y in i2}
rem={tuple(a) for a,b in D['exchanges']['pairs']};ins={tuple(b) for a,b in D['exchanges']['pairs']}
assert rem<=orig and not ins&orig
oatom=Atom(orig,2)
for a,b in D['exchanges']['pairs']:
 x,y=b
 assert {(u,v) for u in nb(x) for v in scan((oatom.rows.get(u,0))&nb_bits(y))}=={tuple(a)}
assert all(x not in nb(u) or y not in nb(v) for (x,y),(u,v) in it.combinations(ins,2))
Jp=orig-rem|ins
Jun={(x,y) for x,y in Jp if not (o2.close(x)>>y)&1}
assert len(Jun)==27488
J10=(len(Jp),len(Jun))
jNeu=atom(Jun,2);jHit=atom(Jp-Jun,2)
G15X=gao(G10,G5);G15AX=gao(G10A,G5);G15DX=gao(G10D,swap(G5))
def het15(G,R,auxH,negH,auxV,negV):
 w=gao(G,R)
 for k in 'ohv':w[k]=tx(G[k],R['o'])
 w['o']+=tx(auxH,R['h'])+tx(auxV,R['v'])
 w['h']+=tx(negV,R['v'])
 w['v']+=tx(negH,R['h']);return w
G15h=het15(G10,G5,jNeu,jHit,jNeu,jHit)
G15Ah=het15(G10A,G5,jNeu,jHit,G10['h']+G10['v'],G10['o'])
G15Dh=swap(G15Ah)
P0={s:getp(globals()[s]) for s in ('G5','G10','G10A','G10D','G15X','G15AX','G15DX','G15h','G15Ah','G15Dh')}
J15words=transform(G15X['B']+G15X['r'])
C2=outside(J15words,G15X['o'])
C3=outside(G15h['o']+G15h['h']+G15h['v'],G15X['o'])
assert (C2,C3)==(12839823,14045805),(C2,C3)
print('independent C1,C2,C3',len(Jun),C2,C3,flush=True)
def gator(s):
 if s in globals() and s.startswith('G'):return globals()[s]
 if s[0]=='s':return swap(gator(s[1:]))
 raise ValueError(s)
pats={}
J15=(count(J15words),C2)
X15=(P0['G15h'][2],C3)
for name,L,A,S1,S2 in [
 ('P10A','G10A','G10A',J10,own(P0['G10'])),
 ('P15X','G15X','G15h',J15,J15),
 ('P15A8','G15AX','G15Ah',J15,J15),
 ('P15A5','G15AX','G15Ah',J15,X15),
 ('P15Ah','G15AX','G15Ah',J15,own(P0['G15X']))]:
 pats[name]=(gator(L),params(P0[A]),S1,S2,None)
def width(X):return sum(a.w for a in X[0])
def canonical(X):
 return {1:G5,2:G10,3:G15h}[width(X['o'])]
def pattern(name):
 if name in pats:return pats[name]
 if name.startswith('S<'):
  a,b,x=name[2:-1].split(',')
  A,B=gator(a),gator(b)
  L,J0,JH,JV,_=pats[x]
  assert getp(L)==getp(A)
  ref=gao(A,B)
  main=gao(canonical(A),canonical(B))
 elif name.startswith('N<'):
  S,c=name[2:-1].rsplit('>,',1)
  A,J0,JH,JV,J=pattern(S+'>')
  B=gator(c);ref=gao(A,B)
  main=gao(J,canonical(B))
  L=A
 else:raise ValueError(name)
 l=getp(L);b=getp(B);left=getp(ref)
 H=hp(l,b,J0,JH,JV)
 assert H[:2]==left[:2]
 I=main['B']+main['r']
 w=width(ref['o'])
 J=(count(I),outside(transform(I),ref['o']))
 print(name,5*w,J,flush=True)
 out=(ref,params(H),J,J,main);pats[name]=out;return out

import pathlib
rules=json.load(open('rules.json'))
labels='BNADOHV'
rel={'B':'OHV','N':'ADOHV','A':'NDH','D':'NAV','O':'BN','H':'BNA','V':'BND'}
def separated(u,v):return any(b in rel[a] for a,b in zip(u,v))
for s,r in rules.items():
 if isinstance(r,dict):
  assert set(r)==set(labels)
  assert all(separated(u,v) for x in r for u,v in it.combinations(r[x],2))
  assert all(separated(u,v) for x in r for y in rel[x] for u in r[x] for v in r[y])
 else:assert all(separated(u,v) for u,v in it.combinations(r,2))
def val(u,vec):
 return math.prod(vec[i][labels.index(x)] for i,x in enumerate(u))
def compose(rule,vec):
 return tuple(sum(val(u,vec) for u in rule[x]) for x in labels)
def phi(p):
 a,t,s,o,h,v=p;return a-t,o,v,h,t,t,t
tang=json.load(open('tang.json')); profile={'G5':(P0['G5'],5)}
for row in tang['gadgets']:
 if row['op']=='hetgao':
  G,J0,JH,JV,_=pattern(row['pattern'])
  R,d=profile[row['R']]
  S=hp(getp(G),R,J0,JH,JV);d+=5*width(G['o'])
 else:
  S,d=profile[row['of']];S=sigma(S)
 profile[row['name']]=S,d
top=tang['top']
V=[phi(profile[k[4:-1]][0]) for k in top['rule_inputs']]
d=sum(profile[k[4:-1]][1] for k in top['rule_inputs'])
U=compose(rules[top['rule']],V)
C=rules[top['terminal_code']]
M=sum(val(w,[U]*len(w)) for w in C)
assert d*len(C[0])==tang['dimension'] and M==int(tang['M']),(len(str(M)), str(M)[:24],str(tang['M'])[:24])
assert M * 10**(15*680) > 3258838705444608**680
print('independent Tang exact reproduction M^(1/680)',str(M)[:20],flush=True)
if __name__=='__main__': pathlib.Path('tang-profile.json').write_text(json.dumps({'rules':rules,'profile':profile,'V':V,'U':U,'d':d}))
