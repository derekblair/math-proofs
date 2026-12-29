import MathProofs.DyadicRank.StoredWordCompare
import MathProofs.DyadicRank.StoredWordRun

/-! The unconsumed suffix of each sorted support is the remaining
global column order filtered to this row. This is a proof invariant,
not an algorithm for enumerating the columns. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredPivot (order active)
variable {I : Type} {n : ℕ}

def pending (R : I → Finset (Fin n)) (js : List (Fin n)) (i : I) :=
  js.filter fun j => decide (j ∈ R i)

theorem head_mem {ys : List (Fin n)} {x : Fin n} (he : ys.head? = some x) : x ∈ ys := by
  obtain ⟨zs,rfl⟩ := List.head?_eq_some_iff.mp he
  exact List.mem_cons_self

variable [LinearOrder I] [Fintype I]

def heads (L : I → List (Fin n)) :=
  (order I).filterMap fun i => (L i).head?

theorem pick_heads (R : I → Finset (Fin n)) (j : Fin n) (js : List (Fin n))
    (hj : j ∈ active R) (hl : ∀ y ∈ js, j ≤ y) :
    (pick (heads (pending R (j::js)))).1 = some j := by
  rw [(pick_spec _).1,List.min?_eq_some_iff]
  constructor
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact List.mem_filterMap.mpr ⟨i,by simp [order],by simp [pending,hi]⟩
  · intro y hy
    obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hy
    have hm := (List.mem_filter.mp (head_mem he)).1
    rcases List.mem_cons.mp hm with h|h
    · exact h.symm.le
    · exact hl y h

theorem pick_cost (L : I → List (Fin n)) :
    (pick (heads L)).2 ≤ Fintype.card I * width n := by
  refine (pick_spec _).2.trans (Nat.mul_le_mul_right _ ?_)
  rw [← StoredPivot.order_length I]
  exact List.length_filterMap_le _ _

end DyadicRank.StoredStream
