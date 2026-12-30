import MathProofs.DyadicRank.StoredOffsetTree

/-! Depth first execution retains the parent offset and uses the same
higher slots for both children. The list accumulator adds one live
slot per pending summand. -/
noncomputable section
namespace DyadicRank.StoredOffset
open StoredJet (Program Site)
open StoredSink (Driver)
open StoredSink.Links (layers)
open StoredChain (Inputs)
open Tape (Formula)
open Tape.Formula (combine)
variable {n p j d : ℕ} {P Q : Program n p}

def Tree.peak : {P : Program n p} → Tree P → ℕ
  | _, .leaf _ => 1
  | _, .plus l r => max l.peak r.peak + 1
  | _, .minus l => l.peak + 1

abbrev Built (P : Program n p) (d : ℕ) := {v : Tree P // v.peak ≤ d}

def acc (F : Fin j → Program n p) (v : ∀ i, Built (F i) d) (xs : List (Fin j))
    (hd : 1 ≤ d) : Built (StoredPad.acc F xs) (d+xs.length) := by
  induction xs with
  | nil =>
    rw [StoredPad.acc]
    exact ⟨.leaf (Driver.empty n p),hd⟩
  | cons i xs ih =>
    rw [StoredPad.acc,List.length_cons,← Nat.add_assoc]
    exact ⟨.plus ih.val (v i).val,Nat.succ_le_succ
      (max_le ih.property ((v i).property.trans (Nat.le_add_right _ _)))⟩

theorem layers_pos (j : ℕ) : 1 ≤ layers j := by
  cases j <;> rw [layers]
  omega

def build (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p)
    (v : ∀ zs, Driver (F zs).code) : Built (StoredPad.build j w F) (layers j) := by
  induction j generalizing F with
  | zero =>
    rw [StoredPad.build]
    exact ⟨.leaf (v []),le_rfl⟩
  | succ j ih =>
    let a := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => v (w 0 :: zs))
    let b := acc (fun i => StoredPad.build j (combine w i) F)
      (fun i => ih (combine w i) F v) (List.finRange j) (layers_pos j)
    rw [StoredPad.build]
    refine ⟨.plus a.val (.minus b.val),?_⟩
    have hb := b.property.trans_eq (congrArg (layers j + ·) List.length_finRange)
    rw [Tree.peak,Tree.peak,layers]
    exact Nat.succ_le_succ (max_le (a.property.trans (by omega)) (Nat.succ_le_succ hb))

def reduce (a : Fin n) {P : Program (n+n) p} (v : Driver P.code) :
    Built (StoredPad.reduce a P) (layers p) :=
  build p (Sieve.Pinned.middleInputs n p)
    (fun zs => StoredPad.call (StoredCut.grow p 2) P (StoredPad.inputs a zs))
    (fun zs => Driver.call (StoredCut.grow p 2) v (StoredPad.inputs a zs))

end DyadicRank.StoredOffset
