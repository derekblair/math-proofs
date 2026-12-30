import MathProofs.DyadicRank.MomentLinkBank
import MathProofs.DyadicRank.TileController

/-! Run the complete arc stream on fixed banks. A different pair
of tags costs one size comparison and one size addition. -/
namespace DyadicRank.MomentLink
open Batch (bits)
open Route (Input)
open Sieve.Pinned.Discovery (Key)
open TileController (below below_spec)
variable {n : ℕ} {t : Book n} {s : Banks n}

def visit (s : Banks n) (x y : Fin n) : Work n :=
  let i := s.tag x
  let j := s.tag y
  if i = j then (s,0,0)
  else
    let c := below (bits n) (s.size j).val (s.size i).val
    let v := if c.1 then patch s j i else patch s i j
    (v.1,v.2.1,c.2+v.2.2)

theorem occupied (ht : Good t) (x : Fin n) : t.bucket (t.tag x) ≠ [] := by
  have he := (ht.mem (t.tag x) x).mpr rfl
  intro h
  rw [h] at he
  exact List.not_mem_nil he

theorem visit_spec (ht : Good t) (hs : Holds s t) (x y : Fin n) :
    Holds (visit s x y).1 (step t x y).1 ∧ (visit s x y).2.1 = (step t x y).2 ∧
      (visit s x y).2.2 ≤ 2*bits n := by
  by_cases h : t.tag x = t.tag y
  · simp only [visit,step,hs.tags,ite_eq_left h]
    exact ⟨hs,trivial,Nat.zero_le _⟩
  · have hc := below_spec _ _ _ (s.size (t.tag y)).isLt (s.size (t.tag x)).isLt
    simp only [visit,step,hs.tags,ite_eq_right h,hc,decide_eq_true_eq]
    simp only [hs.sizes]
    by_cases he : t.size (t.tag x) ≤ t.size (t.tag y)
    · obtain ⟨ha,hb,hv⟩ := patch_spec ht hs h (occupied ht x)
      simp only [ite_eq_right (not_lt.mpr he),ite_eq_left he]
      exact ⟨ha,hb,by rw [hv,two_mul]⟩
    · obtain ⟨ha,hb,hv⟩ := patch_spec ht hs (Ne.symm h) (occupied ht y)
      simp only [ite_eq_left (lt_of_not_ge he),ite_eq_right he]
      exact ⟨ha,hb,by rw [hv,two_mul]⟩

def sweep : Banks n → List (Key n) → Work n
  | s, [] => (s,0,0)
  | s, e :: es =>
    let a := visit s e.1 e.2
    let b := sweep a.1 es
    (b.1,a.2.1+b.2.1,a.2.2+b.2.2)

theorem sweep_spec (ht : Good t) (hs : Holds s t) (es : List (Key n)) :
    Holds (sweep s es).1 (scan t es).1 ∧ (sweep s es).2.1 = (scan t es).2 ∧
      (sweep s es).2.2 ≤ es.length*(2*bits n) := by
  induction es generalizing t s with
  | nil => exact ⟨hs,rfl,Nat.zero_le _⟩
  | cons e es ih =>
    obtain ⟨ha,hb,hc⟩ := visit_spec ht hs e.1 e.2
    obtain ⟨hx,hy,hz⟩ := ih (step_joined ht _ _).good ha
    refine ⟨hx,congrArg₂ Nat.add hb hy,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (es.length*(2*bits n))]
    exact Nat.add_le_add hc hz

def store (N : Input n) := sweep (boot n) (arcs N)

theorem store_spec (N : Input n) :
    (store N).1.tag = name N ∧ (store N).2.1 = moves N ∧
      (store N).2.2 ≤ Arena.entries N*(2*bits n) := by
  obtain ⟨ha,hb,hc⟩ := sweep_spec (start_good n) (boot_holds n) (arcs N)
  rw [arcs_length] at hc
  exact ⟨ha.tags,hb,hc⟩

end DyadicRank.MomentLink
