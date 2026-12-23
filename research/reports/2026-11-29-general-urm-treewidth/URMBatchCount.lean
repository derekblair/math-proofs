import URMBatches
import URMUnrank

namespace URMTreewidth.Batches
open Finset URMUnrank
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] (G : SimpleGraph V)
  (P : Finset (Sym2 V) → Prop)

/-- A reference count. P can fix the cardinality or a known optimum. -/
noncomputable def count (R A : Finset (Sym2 V)) : ℕ :=
  (∑ M ∈ fiber (univ.filter fun M => IsMatching G M ∧ P M) R A,
    total G M.card M).toNat

noncomputable def target :=
  univ.filter fun M : Finset (Sym2 V) => IsUniquelyRestricted G M ∧ P M

theorem count_eq (R A : Finset (Sym2 V)) :
    count G P R A = (fiber (target G P) R A).card := by
  let F := fiber (univ.filter fun M => IsMatching G M ∧ P M) R A
  have e : fiber (target G P) R A = F.filter (IsUniquelyRestricted G) := by
    ext M
    unfold F target fiber
    simp only [mem_filter]
    unfold IsUniquelyRestricted
    tauto
  have eq : (∑ M ∈ F, total G M.card M) =
      ∑ M ∈ F, if IsUniquelyRestricted G M then (1 : ℤ) else 0 := by
    refine sum_congr rfl fun M hm => cancellation ?_ _ le_rfl
    exact (mem_filter.mp (mem_filter.mp hm).1).2.1
  unfold count
  rw [e,eq,← sum_filter]
  simp

theorem bijective (es : List (Sym2 V)) (R A : Finset (Sym2 V)) (ha : A ⊆ R ∪ es.toFinset) :
    Set.BijOn (unrank (count G P) es R A)
      ↑(range (count G P R A)) ↑(fiber (target G P) R A) :=
  bijection (count_eq G P) es R A ha

end URMTreewidth.Batches
#print axioms URMTreewidth.Batches.count_eq
#print axioms URMTreewidth.Batches.bijective
