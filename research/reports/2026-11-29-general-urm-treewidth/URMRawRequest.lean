import URMRawSetup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

inductive Request where
  | unrank (index : List Bool)
  | rank (target : List Bool)

structure Answer where
  cell : List Bool
  value : Option (List Bool)
  paid : ℕ

def reply (js q d : List Bool) (z : Boot) (a : Request) : Answer :=
  let y := match a with
    | .unrank i => unrankBits js z.next q d i
    | .rank x => rankBits js z.next q d x
  ⟨z.answer,some y.bits,y.paid⟩

/-- No type-level widths or row counts are supplied to the session.
Each request takes a single branch and shares the initial solve. -/
def runBits (bs t input force permit k : List Bool) (a : Request) : Answer :=
  let u := screenBits bs input force
  if u.check.bad then
    ⟨disabled u.info,none,u.work+rejectWork u.info.exponent.length u.info.edges.length⟩
  else
    let z := boot u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
    reply u.info.decisions u.force permit z a

/-- Typed arguments below occur only in the specification. -/
inductive Question (m : ℕ) where
  | unrank (index : Bus (m+1))
  | rank (target : Bus m)

def request : Question m → Request
  | .unrank i => .unrank (List.ofFn i)
  | .rank x => .rank (List.ofFn x)

def project (v : Maps m) : Question m → List Bool
  | .unrank i => List.ofFn (v.unrank i).out.value
  | .rank x => List.ofFn (v.rank x).out.value

def view (s : Pulse.Session n m) (a : Question m) (p : ℕ) : Answer :=
  ⟨record (cellLayout n m) s.answer.out.value,s.maps.map (fun v => project v a),p⟩

theorem exponents (n m : ℕ) :
    (sizes n m).exponent.length = n := Extent.marks_length n

theorem masks (n m : ℕ) :
    (sizes n m).edges.length = m := Extent.marks_length m

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.exponents
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.masks
