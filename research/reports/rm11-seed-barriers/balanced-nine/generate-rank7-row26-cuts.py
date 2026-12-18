from pathlib import Path
from collections import Counter
import subprocess,sys
here=Path(__file__).resolve().parent
if len(sys.argv)==2: logs=Path(sys.argv[1])
else: logs=None
S=set();C=set();counts=Counter()
for tag,r,phase in [
 ('17-618','17 17 17 16 16 1 9 1 1',(20,5)),
 ('19-56','19 18 19 19 19 3 7 1 1',(30,1)),
 ('19-59','19 18 19 19 19 9 1 1 1',(2591,1)),
]:
 b=(logs/(tag+'.log')).read_text() if logs else subprocess.check_output(
    ['./certcuts',str(here/'generic-26.cfg'),*r.split()],text=True)
 a=b.splitlines();n,p=phase
 assert a[-2]==f'phase-test {n} shared-parity {p} full 0'
 assert [a[-1].split()[1],*a[-1].split()[3:7],*a[-1].split()[8:12]]==r.split()
 assert len(a[:-3])==p*48*6
 ns=0
 for line in a[:-3]:
  mode,k,*B=line.split();k=int(k);B=tuple(map(int,B))
  assert B==tuple(sorted(set(B))) and all(0<=x<128 for x in B)
  counts[mode]+=1
  if mode=='SIZE':
   assert len(B)==k!=21;S.add(B);ns+=1
  else:
   assert mode=='CUT' and len(B)==21 and 0<k<128;C.add((k,B))
 assert a[-3]==f'wrong-size {ns}'
assert counts=={'CUT':576,'SIZE':1440} and (len(C),len(S))==(32,48)
short=str(list(map(int,(here/"generic-26.cfg").read_text().splitlines()[2].split())))
print('''import Lean

namespace BalancedNine.Row26PhysicalCuts

def short : List Nat := PLACEHOLDER

def character (x y : Nat) : Int :=
  if ((List.range 7).countP (fun i => (((x >>> i) &&& (y >>> i)) &&& 1) == 1)) % 2 == 0
  then 1 else -1

def coeff (s : List Nat) (u : Nat) : Int := (s.map (fun x => character x u)).sum

def violates (p : Nat × List Nat) : Bool :=
  p.2.length == 21 &&
  decide (0 < p.1 ∧ p.1 < 128 ∧ 11 < (coeff short p.1).natAbs + (coeff p.2 p.1).natAbs)

def correctSize (s : List Nat) : Bool := s.length == 21

def cuts : List (Nat × List Nat) := ['''.replace('PLACEHOLDER',short))
print(',\n'.join(f'  ({k}, {list(B)})' for k,B in sorted(C)))
print(']\n\ndef rejectedSizes : List (List Nat) := [')
print(',\n'.join(f'  {list(B)}' for B in sorted(S)))
print(''']

theorem all_explicit_cuts_fail : cuts.all violates = true := by decide
theorem all_explicit_sizes_fail : rejectedSizes.all (fun s => !correctSize s) = true := by decide

#print axioms all_explicit_cuts_fail
#print axioms all_explicit_sizes_fail

end BalancedNine.Row26PhysicalCuts''')
