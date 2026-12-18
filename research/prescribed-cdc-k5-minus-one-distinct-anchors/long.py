from itertools import product
from sys import argv
def read(fname,n):
 for l in open(fname):
  if not l.startswith('HARD '):continue
  L=list(map(int,l.split()[1:]))
  yield [tube for p in range(n) if (tube:=tuple(L[p*6:p*6+6]))]
for name,n in ([] if argv[1]=='both' else [('TCAP',3),('DCAP',2)]):
 out=set()
 for row in read(name+'0.log',n):
  S=set(g[i] for g in row for i in (0,1,3)) - {-1}
  for j,g in enumerate(row):
   if g[3]<0 or (name=='DCAP' and j!=0):continue
   for x,l,p in product(sorted(set(range(11))-S),range(2),range(2)):
    v=[(*g,-1,0,0) for g in row];v[j]=(*g,x,l,p);out.add(tuple(v))
 with open(name+'-LONG.in','w') as f:
  for row in sorted(out):print(*(i for g in row for i in g),file=f)
 print(name,len(out))

if argv[1]=='both':
 with open('DCAP-BOTHLONG.in','w') as out:
  for l in open('DCAP-LONG.log'):
   if not l.startswith('HARD '):continue
   a=tuple(map(int,l.split()[1:10]));b=tuple(map(int,l.split()[10:19]))
   J=set(a[i] for i in (0,1,3,6))|set(b[i] for i in (0,1,3))
   for z,t,u in product(sorted(set(range(11))-J),range(2),range(2)):
    print(*a,*b[:6],z,t,u,file=out)
