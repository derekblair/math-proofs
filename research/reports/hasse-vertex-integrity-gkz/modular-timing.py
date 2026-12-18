from importlib import import_module
from time import perf_counter
m=import_module("modular-moments")
g=m.g
s=import_module("small-contiguity")
A=s.A
T=m.PrimeTransport(A,1)
Q=g.Transport(A,1)
test=[]
for p in (11,13,17,19,23,29,31,37):
  for i in range(4):
    P=(0,1,2,0,1)+(3,)*max(0,p-9-i)+(4,)*max(0,p-8-i)
    x=(3,0 if i%2 else 2,3+i,1,1)
    try: mo=T.mod(P,x,p)
    except g.Unforced:continue
    test.append((p,P,x,mo))
assert len(test)>6
report=[]
for p,P,x,mo in test[:6]:
 a=perf_counter();v=Q.at(P,x);b=perf_counter()
 z=T.mod(P,x,p);c=perf_counter()
 assert v.numerator*pow(v.denominator,-1,p)%p==mo==z
 report.append((b-a,c-b))
 print(p,len(P),f"{b-a:.3f}",f"{c-b:.3f}",flush=True)
print("total",sum(x for x,y in report),sum(y for x,y in report))
