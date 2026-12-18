"""Exact positive control with synthetic target masks, not a counterexample."""
from pathlib import Path
import subprocess,sys
src=Path(__file__).resolve().parent
profile=(src/'rank7-synthetic-live.profile').read_text().split()
B=[0,3,17,21,27,30,37,50,55,59,63,69,77,81,89,100,102,104,119,126,127]
neg=1001927
def c(a,b):return 1-2*((a&b).bit_count()&1)
def cfg(name):
 a=(src/name).read_text().splitlines()
 return [int(x,16) for x in a[0].split()],list(map(int,a[1].split())),list(map(int,a[2].split()))
def shiftQ(p,t):
 return sum(1<<(x^t) for x in range(32) if p>>x&1)
Q,shift,A=cfg('rank7-synthetic-live.cfg')
orig,origShift,origA=cfg('row24-plane-1-2.cfg')
assert A==origA and len(B)==len(set(B))==21
def cap(B):
 return max(abs(sum(c(a,y) for a in A))+abs(sum(c(b,y) for b in B)) for y in range(1,128))
assert cap(B)==11
P=[]
for h in range(4):
 g=[sum(c(b&3,h)*(1-2*((neg>>i)&1)) for i,b in enumerate(B) if b>>2==x)%3 for x in range(32)]
 assert int(profile[1+h])==sum(z!=0 for z in g)
 P.append(sum(1<<y for y in range(32) if sum(z*c(y,x) for x,z in enumerate(g))%3))
assert int(profile[0])==len({b>>2 for b in B})
assert P==[shiftQ(p,t) for p,t in zip(Q,shift)]
orig=[shiftQ(p,t) for p,t in zip(orig,origShift)]
assert sum((p&~q).bit_count()+2*(q&~p).bit_count() for p,q in zip(P,orig))==75
print('Known positive for synthetic masks; exact defect 75 on original row-24 masks.')
live=[]
for bin in sys.argv[1:]:
 z=subprocess.check_output([bin,str(src/'rank7-synthetic-live.cfg'),*profile],text=True).splitlines()
 assert z[-2]=='phase-test 8 shared-parity 1 full 1' and len(z)==3
 assert z[0].startswith('LIVE ')
 b=list(map(int,z[0].split()[1:]))
 assert len(b)==len(set(b))==21 and cap(b)<=11
 live.append(z[0]);print(Path(bin).name,z[0])
assert len(set(live))<=1
