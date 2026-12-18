from fixture import build,mincut,solve,adj
from pathlib import Path
E,L=build()
print(mincut(E,L))
U={frozenset((a,b)):c for a,b,c in solve(E,L)}
J=adj(E);r=next(iter(L));n=J[r][0]
def encode(v,p):
    c=U[frozenset((v,p))]
    if v in L:return f'(T.leaf {L[v]} {c})'
    a,b=(x for x in J[v] if x!=p)
    return f'(T.fork {c} {encode(a,v)} {encode(b,v)})'
s='''import Std

namespace NineMarkFixture
set_option maxRecDepth 16384
set_option maxHeartbeats 0
inductive T where
| leaf (mark stem : Nat)
| fork (stem : Nat) (a b : T)

def stem : T → Nat
| .leaf _ c => c
| .fork c _ _ => c

def proper : T → Bool
| .leaf _ c => (c>0) && (c<4)
| .fork c a b => (c>0) && (c<4) && (c != stem a) && (c != stem b) &&
    (stem a != stem b) && proper a && proper b

def flux (u : Nat) : T → Nat
| .leaf m c => if u == m then c else 0
| .fork _ a b => flux u a ^^^ flux u b

def bit (x : Bool) : Nat := if x then 1 else 0

def cut (pins : Nat) (parent : Bool) : T → Nat
| .leaf m _ => bit ((Nat.testBit pins m) != parent)
| .fork _ a b => min (bit parent + cut pins false a + cut pins false b)
                        (bit (!parent) + cut pins true a + cut pins true b)

def witness : T := '''+encode(n,r)+'''

example : proper witness = true := by decide
example : stem witness = 1 := by decide
example : ([0,1,2,3,4,5].all fun m =>
  (flux m witness ^^^ (if m == '''+str(L[r])+''' then 1 else 0)) == 0) = true := by decide

def cutList := (List.range 31).map fun s => cut (s+1) (Nat.testBit (s+1) '''+str(L[r])+''') witness
example : cutList = '''+str(mincut(E,L)[1])+''' := by decide
example : (cutList.all fun q => decide (q >= 4)) = true := by decide

end NineMarkFixture
'''
Path('Fixture.lean').write_text(s)
