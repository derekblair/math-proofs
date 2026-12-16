"""Lean local check: force the explicit missed block, independently expand only compatible transversals."""
from pathlib import Path
from itertools import islice

def readTrip(s):u=list(map(int,s.split()));return [tuple(u[i:i+3])for i in range(0,len(u),3)]
def bitMask(t):return sum(1<<v for v in t)
data=[]
for fn in sorted(Path('.').glob('cyclic[0-7].cert')):
  number=fn.stem[-1]
  B=readTrip(fn.with_suffix('.sts').read_text())
  cases=list(readTrip(s)for s in fn.with_suffix('.kts').read_text().splitlines())
  for s in fn.read_text().splitlines():
   if not s.startswith('LARGE '):continue
   pre,rest=s.split(' :',1)
   idx,h,n,miss,count=map(int,pre.split()[1:])
   assert n>=9
   t=B[miss];C=cases[idx-1]
   excluded=[k for k in range(13) if not h>>k&1]
   rows=[C[9*k:9*k+9]for k in range(13)]
   role=next(k for k,row in enumerate(rows)if t in row)
   assert role not in excluded
   candidateRows=[[bitMask(b)for b in row]for r,row in enumerate(rows)if r not in excluded and r!=role]
   assert len(candidateRows)==8
   # Independent direct exact cover forcing the blocker.
   def pos(i,seen):
    return i==8 or any(pos(i+1,seen|b)for b in candidateRows[i] if not (b&seen))
   assert not pos(0,bitMask(t))
   data.append((number,idx,miss,bitMask(t),candidateRows))
print('''import Init.Data.Nat.Bitwise
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace CyclicBlocker

/-- Given one forced triple, test whether it can be completed by one
pairwise disjoint triple from each of the other available base roles. -/
def fill (seen : Nat) (rs : List (List Nat)) : Bool :=
  match rs with
  | [] => true
  | r::rs => r.any (fun b => (seen &&& b) == 0 && fill (seen ||| b) rs)

''')
for j,(f,i,m,t,R) in enumerate(data):
 print(f'-- Cyclic STS {f}; base resolution {i}; missing permitted block {m}.')
 print(f'theorem exclude_{j:02} : fill {t} {R} = false := by decide')
 print(f'#print axioms exclude_{j:02}')
print('end CyclicBlocker')
assert len(data)==16
