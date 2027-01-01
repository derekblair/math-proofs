import MathProofs.DyadicRank.StoredWordProject
import MathProofs.DyadicRank.StoredBuildStrip

/-! Both scalar banks are built from naturals. Outside the
source shore the left bank is zero, as in the field strip. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredPivot (mat)
open Sparse (support)
open Route (Input)
variable {n b q : ℕ} [Fact q.Prime]

def bank (I : Type) (b : ℕ) (N : Input n) (s t : Finset (Fin n)) (u : Finset s)
    (P : Matrix s u ℕ) : StoredBuild.Col n I :=
  (StoredPivot.order u).map fun i =>
    (fun x => StoredDigit.numeral b (if hx : x ∈ s then P ⟨x,hx⟩ i else 0),
     fun y => StoredDigit.numeral b (mat ℕ (support N s t) i.val y))

theorem bank_eq (I : Type) (b : ℕ) (N : Input n) (s t : Finset (Fin n)) :
    let R := support N s t
    let u := (StoredPivot.plan (ZMod q) R).ids
    bank I b N s t u (Bits.words (StoredPivot.project (ZMod q) R u)) =
      StoredBuild.factors I q b N s t := by
  dsimp only [bank,StoredBuild.factors,StoredPivot.strip]
  rw [List.map_map,binary q]
  refine List.map_congr_left fun i _ => Prod.ext ?_ rfl
  funext x
  by_cases h : x ∈ s
  · simp only [Function.comp_apply,dite_eq_left h,Bits.words_apply]
  · simp only [Function.comp_apply,dite_eq_right h,ZMod.val_zero]

def factors (I : Type) (b q : ℕ) (N : Input n) (s t : Finset (Fin n)) :=
  let R := support N s t
  let a := plan b q R
  let c := project b q R a.1
  (bank I b N s t a.1 c.1,a.2+c.2)

theorem factors_spec (I : Type) (hq : q ≤ 2^b) (N : Input n) (s t : Finset (Fin n)) :
    (factors I b q N s t).1 = StoredBuild.factors I q b N s t ∧
    (factors I b q N s t).2 ≤ StoredPivot.cutFee q N s t * rate b := by
  let R := support N s t
  let a := StoredPivot.plan (ZMod q) R
  obtain ⟨he,hc⟩ := plan_spec hq R
  obtain ⟨hv,ht⟩ := project_spec hq R a.ids
  dsimp only [factors]
  rw [he,hv]
  refine ⟨bank_eq I b N s t,(Nat.add_le_add hc ht).trans ?_⟩
  rw [← add_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← add_assoc]
  exact Nat.le_add_right _ _

end DyadicRank.StoredWord
