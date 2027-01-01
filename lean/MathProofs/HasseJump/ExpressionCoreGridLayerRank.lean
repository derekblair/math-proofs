import MathProofs.HasseJump.ExpressionCoreGridSparse
import MathProofs.HasseJump.ExpressionCoreGridObstruction

/-! # The cost in rank of skipping levels

A union of two sides has cut rank at most the sum of their cut ranks.
Thus even the sparsest phase of a presentation must contain a high-rank
support when the embedded grid is sufficiently large.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (target)
open Probe (cutRank owners pool_full pool_submodular)
open Exterior (Guided)

variable {V K : Type} [DecidableEq V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G]

theorem subadditive (S T : Finset V) :
    cutRank G (S ∪ T) ≤ cutRank G S + cutRank G T := by
  have meet : owners S ∩ owners T = owners (S ∩ T) := by ext; simp [owners]
  have join : owners S ∪ owners T = owners (S ∪ T) := by ext; simp [owners]
  have le := pool_submodular G (owners S) (owners T)
  rw [meet,join,pool_full,pool_full,pool_full,pool_full] at le
  have := card_union_add_card_inter S T
  omega

theorem layers_low {r i k : ℕ} {t : Term V K} (pos : 0 < k) (le : i ≤ r)
    (small : ∀ S ∈ marks r t i, cutRank G S ≤ k) :
    cutRank G t.verts ≤ 2^i*k ∧ Guided (fun S => cutRank G S ≤ 2^r*k) t := by
  have base (S : Finset V) (sz : S.card ≤ 1) (a : ℕ) : cutRank G S ≤ 2^a*k :=
    (Probe.rank_le_load G S).trans ((Cuts.load_le G S).trans
      (sz.trans (Nat.mul_pos (Nat.pow_pos (by decide)) pos)))
  induction t generalizing i with
  | empty _ => exact ⟨base _ (by simp [Term.verts]) _,base ∅ (by simp) _⟩
  | leaf x _ => exact ⟨base _ (by simp [Term.verts]) _,base {x} (by simp) _⟩
  | paint _ _ _ ih | link _ _ _ ih => exact ih le small
  | fork u v il ir =>
    have inc := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [marks] at small
    split at small
    next empty =>
      obtain ⟨a,g⟩ := il le (fun S h => small S (mem_union_left _ h))
      obtain ⟨b,w⟩ := ir le (fun S h => small S (mem_union_right _ h))
      have root : cutRank G (u.verts ∪ v.verts) ≤ 2^i*k := by
        rcases empty with h|h
        · rwa [h,empty_union]
        · rwa [h,union_empty]
      exact ⟨root,root.trans inc,g,w⟩
    next =>
      have step : advance r i ≤ r := by unfold advance; split <;> omega
      obtain ⟨a,g⟩ := il step (fun S h => small S (mem_union_right _ (mem_union_left _ h)))
      obtain ⟨b,w⟩ := ir step (fun S h => small S (mem_union_right _ (mem_union_right _ h)))
      have root : cutRank G (u.verts ∪ v.verts) ≤ 2^i*k := by
        cases i with
        | zero =>
          rw [pow_zero,one_mul]
          exact small _ (mem_union_left _ (by simp))
        | succ i =>
          have sum := (subadditive G u.verts v.verts).trans (Nat.add_le_add a b)
          rwa [pow_succ',mul_assoc,two_mul]
      exact ⟨root,root.trans inc,g,w⟩

theorem high_mark {p : Poset} {r i k m h j : ℕ} {t : Term (Fin p.code.N) (Fin j)}
    {d : Bool} (size : m = 6*h) (grid : Induced p m) (pos : 0 < k)
    (large : 2^r*k < h) (pres : t.Presents d (target d p)) (le : i ≤ r) :
    ∃ S ∈ marks r t i, k < cutRank (target false p) S := by
  by_contra! low
  obtain ⟨S,hit,rank,_⟩ := witness size (by omega) grid pres
  exact large.not_ge (rank.trans (hit _ (layers_low _ pos le low).2))

end HasseJump.Clique.Search.Cores.Traces.Grid
