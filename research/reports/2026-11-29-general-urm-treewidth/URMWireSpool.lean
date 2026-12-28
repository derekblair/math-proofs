import URMWireCost
import URMSpoolTrials

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Linker Linker.Template Linker.Producer Stream.Spool RowJoin
open Sequential (pull pull_spec)
open Sequential.Serial (duplicate_eq)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

variable {b n m w : ℕ}

theorem from_bits (a : Bus b) : (Sequential.pull b (List.ofFn a)).value = a := by
  have h := pull_spec b a []
  rw [List.append_nil] at h
  rw [h]

/-- Typed continuations, as in the earlier writer. The updated
mask and both decisions now come from the serial guard. -/
def afterEdge (s : Row b n m) (x y : Fin b) (take : Bool) (r : EdgeResult) :
    Option (URMForestLift.Reduction.Output.Entry b) :=
  let z := edgeScan s x y take (Sequential.pull b r.next).value
  if r.active then (if r.allowed then z.value else none)
  else if take then none else some ⟨n,m,s,1⟩

def afterForget (s : Row b n m) (x : Fin b) (r : ForgetResult) :=
  let d := slotDepth b (b+(n+1)) m
  let f := fun i : Fin m => (s.2.2.2.2 (.inr i)).val
  let z := feed (Sequential.pull b r.active).value (Sequential.pull b r.covered).value (onBag 0 (vertexRank s))
    (segment s) (Forget.pairs s x) (terminals n 1 s.1)
    (copyWords d f s.2.2.2.1) (copyWords_spec d f s.2.2.2.1) (fun i => rank_le s (.inr i))
  if r.allowed then z.value else none

def sendForget (w n m : ℕ) (x : Fin b) (u : State b) (xs tags : List Bool) (z : Bank) :=
  let r := forget b xs tags
  (optionalRow n (Seed.fixed (w := w)) (1 : Word m) (afterForget u.2.2 x r) z,r.work)

/-- Take consumes the first copy of the two tags. Skip uses the
second copy and reads the payload returned by take. The work
component covers the guard calls and the tag fork only. -/
def sendEdge (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b)
    (xs tags : List Bool) (z : Bank) :=
  let d := fieldWidth b u.1 u.2.1
  let a := portCopy tags
  let t := edge b u.2.1 d true xs a.kept
  let k := optionalRow n (Seed.take e) (-(base m : Word m)) (afterEdge u.2.2 x y true t) z
  let l := edge b u.2.1 d false t.kept a.made
  (optionalRow n (Seed.skip e) (1 : Word m) (afterEdge u.2.2 x y false l) k,
    a.extra+t.work+l.work)

def tags (x y : Fin b) := tag x.val (tag y.val [])

theorem sendForget_eq (w n m : ℕ) (x : Fin b) (u : State b) (z : Bank) :
    sendForget w n m x u (payload u.2.2) (tag x.val []) z =
      (emitForget w n m x u z,forgetFee b u.1 u.2.1 x.val) := by
  simp only [sendForget,forget_eq,afterForget,from_bits,emitForget,dropTrial,dropScan]

theorem sendEdge_eq (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) (z : Bank) :
    sendEdge n m e x y u (payload u.2.2) (tags x y) z =
      (decideEdge n m e x y u z,pairFee b u.1 u.2.1 x.val y.val) := by
  simp only [sendEdge,tags,portCopy_eq,duplicate_eq,tag_length,List.length_nil,add_zero,
    edge_eq,afterEdge,from_bits,decideEdge,edgeTrial,pairFee,two_mul,add_assoc]

theorem handles (w n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    Handles (seedField w n m) (dropGroup w n m x u)
      (fun z => (sendForget w n m x u (payload u.2.2) (tag x.val []) z).1) ∧
    Handles (seedField w n m) (edgeGroup n m e x y u)
      (fun z => (sendEdge n m e x y u (payload u.2.2) (tags x y) z).1) := by
  simp only [sendForget_eq,sendEdge_eq]
  exact ⟨emitForget_spec w n m x u,decideEdge_spec n m e x y u⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.from_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.sendForget_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.sendEdge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.handles
