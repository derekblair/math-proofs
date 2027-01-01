import URMWireTap
import URMRosterTarget
import URMForestUnary

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing CodeGen.Roster
open Sequential (frames frames_cons frames_length)
open Sequential.Serial (dropWord dropWord_eq)
open Sequential.Serial.Memory.Frame (marks marks_succ)

variable {k w b n m : ℕ}

/-- The index has no stop. Skip a complete word per mark,
extract the next one, then drain both spares and the suffix. -/
def rank (w : ℕ) : List Bool → List Bool → ℕ → List Bool × ℕ
  | _::i, xs, p =>
    let a := Align.skipBits w xs (p+3)
    rank w i a.1 a.2
  | [], xs, p =>
    let a := Offer.word w xs
    let u := dropWord a.first (p+1+a.work)
    let v := dropWord a.second u
    (a.main,dropWord a.rest v)

def rankFee (k w i : ℕ) := 3*(k*w)+28*w+8+i*(w+4)

theorem rank_eq (a : Fin k → Bus w) (i : Fin k) (p : ℕ) :
    rank w (marks i.val) (frames (raw w) a) p =
      (List.ofFn (a i),p+rankFee k w i.val) := by
  induction k generalizing p with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let t := fun j : Fin k => a j.succ
    have head : frames (raw w) a = List.ofFn (a 0) ++ frames (raw w) t :=
      frames_cons (raw w) a
    rw [head]
    cases i using Fin.cases
    · simp only [Fin.val_zero,show marks 0 = [] from rfl,rank,Offer.word_eq,dropWord_eq,
        List.length_ofFn,frames_length,rankFee]
      congr 1 <;> ring
    · rename_i i
      have skip := Align.skip_eq (List.ofFn (a 0)) (frames (raw w) t) (p+3)
      rw [List.length_ofFn] at skip
      rw [Fin.val_succ,marks_succ,rank]
      simp only [skip,ih,rankFee,t]
      congr 1 <;> ring

/-- Row and transition word widths may differ. The comparison
uses the canonical payload width even on a saturated bag. -/
theorem same (s : Row b n m) (x y : Fin b) :
    let u := fun i : Fin b => Canon.rankBus (Canon.pins s) (.inl i)
    let d := slotDepth b (b+(n+0)) (m+1)
    compareAll (List.ofFn (u x)) (List.ofFn (u y)) false 0 =
      ((equalWord (digits d (vertexRank s x)) (digits d (vertexRank s y))).value,
        8*fieldWidth b n m+3) := by
  intro u d
  have read (i : Fin b) : number (fieldWidth b n m) (u i) = vertexRank s i :=
    Canon.rank_value s (.inl i)
  have agree : u x = u y ↔ digits d (vertexRank s x) = digits d (vertexRank s y) := by
    constructor
    · intro h
      exact congrArg (digits d) ((read x).symm.trans ((congrArg (number _) h).trans (read y)))
    · intro h
      have eq := congrArg (number d) h
      rw [number_digits _ _ (vertex_fit s x),number_digits _ _ (vertex_fit s y)] at eq
      have atSlot (i : Fin b) : u i = digits (fieldWidth b n m) (vertexRank s i) := by
        simp only [u,Canon.rankBus,Canon.pins,Equiv.symm_apply_apply,vertexRank]
      rw [atSlot,atSlot,eq]
  have cmp : (equalWord (u x) (u y)).value =
      (equalWord (digits d (vertexRank s x)) (digits d (vertexRank s y))).value := by
    apply Bool.eq_iff_iff.mpr
    rw [equalWord_spec,equalWord_spec]
    exact agree
  rw [compare_eq,← cmp]
  simp only [equalWord,Bool.false_or,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.rank_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.same
