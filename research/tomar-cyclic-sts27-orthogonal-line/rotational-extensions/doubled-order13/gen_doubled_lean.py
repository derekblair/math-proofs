"""Verify all large masks one orbit and replay no transversal through an explicit blocker."""
from itertools import combinations
from pathlib import Path
import argparse
p=argparse.ArgumentParser();p.add_argument('dir');a=p.parse_args()
p=Path(a.dir)/'0026.sts'
T=[tuple(map(int,r.split()))for r in p.read_text().splitlines()]
B=[sum(1<<x for x in t)for t in T]
R=[list(range(i*9,(i+1)*9))for i in range(13)]
def bits(x):
 while x:
  b=(x&-x).bit_length()-1; x^=1<<b;yield b
def rows(rem,F,P):
 if not F:
  if not rem:yield P
  return
 a,*Q=F
 for j in R[a]:
  if rem&B[j]==B[j]:yield from rows(rem^B[j],Q,P|1<<j)
want={}
for C in combinations(range(13),4):
 if 0 not in C:continue # every rotation orbit of 4 omitted roles meets this slice
 A=[i for i in range(13)if i not in C]
 found=list(rows((1<<27)-1,A,0))
 if len(found)>=9:want[C]=found
assert len(want)==4
C=min(want)
big=sorted({tuple(sorted((c+s)%13 for c in C))for s in range(13)})
assert set(want)=={r for r in big if 0 in r}
W=want[C]
assert len(W)==12
uncovered={i for i in range(117)if i//9 not in C and all(not m>>i&1 for m in W)}
k=min(uncovered)
roles=[i for i in range(13)if i not in C and i!=k//9]
expected=[[B[j]for j in R[d]]for d in roles]
assert all(0<=x for y in expected for x in y)
print(f'''import Init.Data.Nat.Bitwise
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace DoubledThirteen
def fill (seen : Nat) (roles : List (List Nat)) : Bool :=
  match roles with
  | [] => true
  | r::rs => r.any (fun b => (seen &&& b) == 0 && fill (seen ||| b) rs)
-- Omitted classes {list(C)}, blocked cross or inner triple {T[k]}, block index {k}.
theorem no_transversal_through_blocker : fill {B[k]} {expected} = false := by decide

abbrev Block := Nat × Nat × Nat
def geometry : List (List Block) := {str([T[9*i:9*i+9]for i in range(13)])}
def rotate (a : Nat) := if a < 13 then (a+1)%13 else
  if a<26 then 13+(a-13+1)%13 else 26
def move (t : Block) : Block :=
  let (a,b,c) := (rotate t.1, rotate t.2.1, rotate t.2.2)
  (min a (min b c), a+b+c - min a (min b c) - max a (max b c),max a (max b c))
theorem cyclic_role_action :
   (List.range 13).all (fun i =>
     ((geometry[i]!).map move).all (geometry[(i+1)%13]!).contains) = true := by decide
def largeMasks : List Nat := {str([sum(1<<v for v in r)for r in big])}
def shift (m : Nat) := (m*2)%8192 + m/4096
def shifts (m : Nat) : Nat → List Nat | 0 => [] | k+1 => m :: shifts (shift m) k
theorem one_large_mask_orbit : 
    (shifts {sum(1<<c for c in C)} 13).all largeMasks.contains &&
    largeMasks.all (shifts {sum(1<<c for c in C)} 13).contains = true := by decide
#print axioms no_transversal_through_blocker
#print axioms cyclic_role_action
#print axioms one_large_mask_orbit
end DoubledThirteen
''')
