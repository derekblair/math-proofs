import MathProofs.HasseJump.AnnotationCount
import MathProofs.HasseJump.AnnotationSize
import MathProofs.HasseJump.SlotIndex

/-! # Bounds on retained keys and the output of a prefix query -/

namespace HasseJump.Clique.Verifier.Counter
open Finset

variable {V K : Type} [DecidableEq K] [Fintype K] [DecidableEq V]
  {ks : List K} {t : Term V K}

/-- The bound covers intermediate nodes, even those whose local checks
failed. It charges every report, reachable or otherwise. -/
theorem keys_bound (all : ∀ i, i ∈ ks) (valid : t.Valid) (p : List Bool) :
    ((table ks t).query p).keys.card ≤
      2 * tableSize 4 (4 * Nat.card K) * (t.verts.card + 1) := by
  classical
  letI : Finite (Script.Report K) := Script.finite_report K
  letI := Fintype.ofFinite (Script.Report K)
  have sub : ((table ks t).query p).keys ⊆
      (univ : Finset (Script.Report K)) ×ˢ range (t.verts.card + 1) := by
    intro y hy
    obtain ⟨w,hw⟩ := (table_correct all t).stored p y hy
    obtain ⟨u,X,f,s,parse,e⟩ := mem_entry hw
    have size : Script.tails s = y.2 := congrArg (fun z : List Bool × Row K => z.2.2) e
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr
      (Nat.lt_succ_of_le (size ▸ parse.tails_le valid))⟩
  have result := card_le_card sub
  rw [card_product,card_range,card_univ,← Nat.card_eq_fintype_card,Script.card_report] at result
  exact result

variable [Fintype V] {D : V → V → Prop}
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

theorem count_bound (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (p : List Bool) (j : ℕ) :
    count ks t p j < 2 ^ (2 * Fintype.card V + 1) := by
  classical
  rw [count_eq term reach all,pow_succ]
  have upper := Slots.family_bound (E := coversB lt) (family ks t lt p j)
    (fun _ h => (mem_filter.mp h).2.1)
  have pos : 0 < 2 ^ (2 * Fintype.card V) := Nat.pow_pos (by decide)
  omega

end HasseJump.Clique.Verifier.Counter
