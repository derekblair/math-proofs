import Mathlib

/-! Exact finite quartic functional coverage at p = 5, 7.
The geometric replay and the general group argument are separate. -/
namespace Mathproofs.PetersenClassTenFinite
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev Triple := Int × Int × Int
abbrev Profile := List (Int × Int) × List Triple

def good (p : Int) (f : Triple) (q : Profile) : Bool :=
  let (a,b,c) := f
  let (u,v) := q
  u.all (fun (x,y) => (-x*a+y*b) % p != 0 || (-x*b+y*c) % p != 0)
  && v.all (fun (x,y,z) => (x*a-y*b+z*c) % p != 0)

def swap (v : Triple) : Triple :=
  let (a,b,c) := v
  (-c,-b,-a)

def normalized (p : Nat) : List Triple :=
  let r := (List.range p).map Int.ofNat
  (r.flatMap (fun b => r.map (fun c => (1,b,c)))) ++
    r.map (fun c => (0,1,c)) ++ [(0,0,1)]

def covered (p : Nat) (cs : List Profile) : Bool :=
  (normalized p).all fun f => cs.any fun q => good p f q || good p (swap f) q

def profiles5 : List Profile := [
  ([(0, 1), (0, 2), (3, -3), (3, -2)], [(0, 1, 1)]),
  ([(1, 0), (3, -4)], [(0, 1, 0)])
]

theorem covers5 : (normalized 5).length = 31 ∧ covered 5 profiles5 = true := by decide

#print axioms covers5

def profiles7 : List Profile := [
  ([(0, 1), (3, -2), (4, 11), (4, 12), (4, 13)], [(0, 0, 1)]),
  ([(0, 1), (0, 2), (0, 3), (1, 0), (1, 4), (2, 0), (3, -3), (3, -2), (3, -1), (3, 0), (4, -2)], [(0, 1, 0)])
]

theorem covers7 : (normalized 7).length = 57 ∧ covered 7 profiles7 = true := by decide

#print axioms covers7

end Mathproofs.PetersenClassTenFinite
