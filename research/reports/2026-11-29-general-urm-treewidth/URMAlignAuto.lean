import URMAlignStart
import URMRosterSupply

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Stream.Returns (Head)

/-- At a visited row the private count is immaterial to the field
width. Zero below is a fixed parameter of the price and router,
not a claim about how many private names the row contains. -/
def insert (b : ℕ) (x : Head) :=
  let s := measure b (depth b) x.live
  let m := s.count
  let p := insertPrice b 0 m
  let z := prime b (depth b) x.live s rfl (insertion m)
    (fun bits => bill p (one b 0 m s.kept bits))
  extraWork s.work (addTraffic (rowWidth b 0 m + rowWidth b 0 m) z)

def join (b : ℕ) (args : Bool × Head × Head) :=
  let s := measure b (depth b) args.2.1.live
  let t := measure b (depth b) args.2.2.live
  let m := s.count
  let j := t.count
  let p := CodeGen.joinPrice b 0 0 m j
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let z := prime b (depth b) args.2.1.live s rfl f
    (fun bits => bill p (two b 0 0 m j args.1 s.kept t.kept bits))
  extraWork (s.work+t.work) (addTraffic (jointWidth b 0 0 m j + jointWidth b 0 0 m j) z)

variable {b : ℕ} (u : State b) (hu : Good u)

include hu in
theorem field_zero :
    fieldWidth b 0 u.2.1 = fieldWidth b u.1 u.2.1 :=
  (CodeGen.field_eq (b := b) (n := 0) (Nat.zero_le _) hu.2.2.1).trans
    (CodeGen.field_eq hu.2.1 hu.2.2.1).symm

include hu in
theorem width_zero :
    rowWidth b 0 u.2.1 = rowWidth b u.1 u.2.1 := by
  rw [Emit.Feed.row_span,Emit.Feed.row_span,field_zero u hu]

include hu in
theorem dimensions :
    measure b (depth b) (wordOf u).live =
      ⟨(wordOf u).live,(List.ofFn u.2.2.1).reverse,u.2.1,measureFee b u.1 u.2.1⟩ := by
  have eq := measure_eq (b := b) (n := u.1) (m := u.2.1)
    ((rowField b u.1 u.2.1).bits u.2.2)
  rw [rowMask_eq,CodeGen.field_eq hu.2.1 hu.2.2.1] at eq
  exact eq

theorem mask (q : ℕ) {E : Type} [Fintype E] [DecidableEq E] (f : Fin q ≃ E)
    (test : List Bool → Output Bool) :
    prime b (depth b) (wordOf u).live (measure b (depth b) (wordOf u).live) rfl f test =
      extraWork (3*q+5*b+2) (filterBits u.2.2.1 f
        (fun z => Offer.charged (b+q) (slotDepth b b q) test (Offer.flat z))
        (pin_capacity u.2.2.1 f (fits_word b b q))) := by
  apply prime_eq
  exact (prefix_eq (b := b) (n := u.1) (m := u.2.1)
    ((rowField b u.1 u.2.1).bits u.2.2)).1.trans (rowMask_eq u.2.2)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.field_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.width_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.dimensions
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.mask
