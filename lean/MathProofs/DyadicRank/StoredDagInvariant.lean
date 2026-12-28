import MathProofs.DyadicRank.StoredDagEmit

/-! Every cell in the current table is correct and remains available
after emitting later expressions. Equality of computed values does
not cause any identification of syntactically different keys. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (value)
open scoped Classical
variable {I K : Type} [CommRing K] {U s : Finset (Formula I)} {x : I → K} {y : Space U → K}

structure Valid (U : Finset (Formula I)) (x : I → K) (s : Finset (Formula I))
    (y : Space U → K) : Prop where
  subset : s ⊆ U
  input : ∀ i, y (.inl i) = x i
  stored : ∀ t ∈ s, y (cell U t) = value x t

theorem Valid.read (h : Valid U x s y) (a : Formula I) (ha : keys a ⊆ s) :
    y (source U a) = value x a := by
  cases a with
  | leaf i => exact h.input i
  | lit z => exact h.stored _ (ha (by simp [keys]))
  | node m a b => exact h.stored _ (ha (by simp [keys]))

variable [DecidableEq I]

theorem Valid.push (h : Valid U x s y) {t : Formula I} (ht : t ∈ U)
    {g : Gate (Space U)} (he : eval g y = value x t) :
    Valid U x (insert t s) (run (once U s t g) y) := by
  by_cases hm : t ∈ s
  · rw [once,ite_eq_left hm,insert_eq_of_mem hm,run]
    exact h
  rw [once,ite_eq_right hm,run,run]
  refine ⟨?_,fun i => ?_,fun z hz => ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ht
    · exact h.subset hz
  · rw [Function.update_of_ne (input_ne U t i),h.input]
  · rcases mem_insert.mp hz with rfl | hz
    · rw [Function.update_self,he]
    · have hn : cell U z ≠ cell U t := by
        intro e
        have heq := distinct (h.subset hz) ht e
        exact hm (heq ▸ hz)
      rw [Function.update_of_ne hn,h.stored _ hz]

theorem valid_emit (a : Formula I) (ha : keys a ⊆ U) (h : Valid U x s y) :
    Valid U x (s ∪ keys a) (run (emit U a s) y) := by
  induction a generalizing s y with
  | leaf i => simpa only [keys,union_empty,emit,run] using h
  | lit z =>
    rw [after_lit,emit]
    exact h.push (ha (by simp [keys])) rfl
  | node m a b ia ib =>
    have ht : Formula.node m a b ∈ U := ha (by simp [keys])
    have hu : keys a ∪ keys b ⊆ U := fun _ he => ha (mem_insert_of_mem he)
    have hl := ia (fun _ he => hu (mem_union_left _ he)) h
    have hr := ib (fun _ he => hu (mem_union_right _ he)) hl
    have h₁ := hr.read a (fun _ he => mem_union_left _ (mem_union_right _ he))
    have h₂ := hr.read b (fun _ he => mem_union_right _ he)
    rw [after_node,emit,run_append,run_append]
    apply hr.push ht
    cases m
    · exact congrArg₂ (· + ·) h₁ h₂
    · exact congrArg₂ (· * ·) h₁ h₂

end DyadicRank.StoredDag
