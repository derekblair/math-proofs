import MathProofs.HasseJump.RankCache
import Mathlib.Data.List.Dedup

/-! # Pruning by unconditioned numerical upper bounds

The numerical witnesses use clipped weights and ignore the prefix.
Only the test applied to the signed measure is restricted. A zero
coefficient never decides which score to keep.
-/
namespace HasseJump.Sheets
open Finset SignedDecisions SignedBags
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (w : Weight V)

/-- The tests agree below each attainable upper bound, and vanish
strictly below it. Scores may be negative. -/
def Match (E : Arcs V) (b : List V) (k l : Test) : Prop :=
  ∀ S f, Real E S f → ∀ z : ℤ, z ≤ (selectionWeight (clip w) S : ℤ) →
    k (stateOf S b f) z = l (stateOf S b f) z ∧
    (z < (selectionWeight (clip w) S : ℤ) → l (stateOf S b f) z = 0)

variable [DecidableEq V] (p : Rule V)
  {A : Finset V} {E : Arcs V} {b : List V} {M : SumTable} {T : Table}

def Peak (A : Finset V) (E : Arcs V) (b : List V) (M : SumTable) : Prop :=
  ∀ k l, Match w E b k l → M k = model p w A b E l

theorem model_peak (A : Finset V) (E : Arcs V) (b : List V) :
    Peak w p A E b (model p w A b E) := by
  intro k l h
  unfold model integral
  refine sum_congr rfl fun a _ => congrArg (fun x => charge a * x) ?_
  by_cases t : Legal p E (rank a)
  · have r := ((legal_iff p).mp t).1
    simp only [cell,t,ite_true]
    exact congrArg (fun z => polarity (cardRel (tied E (rank a))) * z)
      (h _ _ r _ (score_le w _)).1
  · simp [cell,t]

def targets (T : Table) : Finset Row :=
  (T.map fun e => (e.1,(e.2 : ℤ))).toFinset

/-- Keep the last copy of each numerical row in traversal order. -/
def targetList (T : Table) : List Row :=
  (T.map fun e => (e.1,(e.2 : ℤ))).dedup

theorem mem_targetList {T : Table} {r : Row} : r ∈ targetList T ↔ r ∈ targets T := by
  rw [targetList,List.mem_dedup,targets,List.mem_toFinset]

theorem targetList_nodup (T : Table) : (targetList T).Nodup := List.nodup_dedup _

def prune (T : Table) (M : SumTable) : Data :=
  (targetList T).map fun r => (r,M (point r))

theorem prune_length (T : Table) (M : SumTable) : (prune T M).length ≤ T.length := by
  rw [prune,List.length_map,targetList]
  exact (List.dedup_sublist _).length_le.trans_eq (List.length_map _)

theorem read_prune (T : Table) (M : SumTable) (k : Test) :
    read (prune T M) k = ∑ r ∈ targets T, M (point r) * k r.1 r.2 := by
  simp only [read,prune,List.map_map,Function.comp_def]
  have h : (targetList T).toFinset = targets T :=
    Finset.ext fun _ => List.mem_toFinset.trans mem_targetList
  rw [← List.sum_toFinset _ (targetList_nodup T),h]

omit [DecidableEq V] in
/-- Any nonzero test on a stored row certifies that its point test
vanishes on strictly dominated scores. -/
theorem target_test (ok : Correct (clip w) E b T) {k l : Test}
    (h : Match w E b k l) {r : Row} (m : r ∈ targets T) (nz : k r.1 r.2 ≠ 0) :
    Match w E b (point r) (point r) := by
  obtain ⟨⟨s,n⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨U,g,hu,le,eq⟩ := ok.real _ mem
  change s = stateOf U b g at eq
  subst s
  have e := (h U g hu n (Int.ofNat_le.mpr le)).1
  intro S f hs z _
  refine ⟨rfl,fun lt => ?_⟩
  unfold point
  split
  · next a =>
    change (stateOf S b f,z) = (stateOf U b g,(n : ℤ)) at a
    obtain ⟨a₁,a₂⟩ := Prod.mk.inj a
    have v := (h S f hs z lt.le).2 lt
    rw [a₁,a₂] at v
    exact (nz (e.trans v)).elim
  · rfl

omit [DecidableEq V] in
theorem target_expansion (ok : Correct (clip w) E b T) {k l : Test}
    (h : Match w E b k l) {S : Arcs V} {f : V → ℕ} (r : Real E S f) :
    (∑ a ∈ targets T, point a (stateOf S b f) (score w S) * k a.1 a.2) =
      l (stateOf S b f) (score w S) := by
  let x := (stateOf S b f,score w S)
  have le := score_le w S
  have eq := (h S f r _ le).1
  by_cases mem : x ∈ targets T
  · rw [sum_eq_single_of_mem x mem]
    · simpa [point,x] using eq
    · intro a _ ne
      rw [point,ite_eq_right (Ne.symm ne),zero_mul]
  · obtain ⟨n,hn,bound⟩ := ok.cover S f r
    obtain ⟨U,g,hu,lo,s⟩ := ok.real _ hn
    change stateOf S b f = stateOf U b g at s
    have strict : score w S < (n : ℤ) := by
      refine lt_of_le_of_ne (le.trans (Int.ofNat_le.mpr bound)) ?_
      intro he
      apply mem
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,hn,Prod.ext rfl he.symm⟩)
    have low := strict.trans_le (Int.ofNat_le.mpr lo)
    have zero := (h U g hu _ low.le).2 low
    rw [← s] at zero
    rw [zero]
    apply sum_eq_zero
    intro a ha
    have ne : x ≠ a := fun t => mem (t.symm ▸ ha)
    rw [point,ite_eq_right ne,zero_mul]

theorem prune_peak (ok : Correct (clip w) E b T) (best : Peak w p A E b M) :
    Peak w p A E b (read (prune T M)) := by
  intro k l h
  rw [read_prune]
  calc
    _ = ∑ r ∈ targets T, model p w A b E (point r) * k r.1 r.2 := by
      apply sum_congr rfl
      intro r m
      by_cases nz : k r.1 r.2 = 0
      · rw [nz,mul_zero,mul_zero]
      · rw [best _ _ (target_test w ok h m nz)]
    _ = _ := by
      unfold model integral
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      by_cases t : Legal p E (rank a)
      · have r := ((legal_iff p).mp t).1
        simp only [cell,t,ite_true]
        rw [← target_expansion w ok h r,mul_sum,mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      · simp [cell,t]

end
end HasseJump.Sheets
