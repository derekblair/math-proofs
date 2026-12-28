import MathProofs.DyadicRank.StoredQuotLocal
import MathProofs.DyadicRank.MomentTwinSymmetric
import MathProofs.DyadicRank.StoredDagGap

/-! A union of vertex-disjoint complete bipartite graphs can
have arbitrarily many parts. Each middle vertex still sees at
most one representative of each orientation. -/
noncomputable section
namespace DyadicRank.StoredQuot
open Finset
open MomentTwin (Undirected canonical_left canonical_right)
open Route (Input)
open StoredDag (across)
open MomentLocal (quota)
open MomentGrid (rankScale)
variable {n p : ℕ} {N : Input n}

theorem one_class {s : Finset (Fin n)} {f : Fin n → Fin n}
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y) :
    (s ∩ (reps f).toFinset).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  obtain ⟨ay,by'⟩ := mem_inter.mp hy
  exact (((reps_spec f).2 x).mp bx).symm.trans
    ((h x ax y ay).trans (((reps_spec f).2 y).mp by'))

theorem disjoint_bound (hs : Undirected N)
    (h : ∀ a x y, a ∈ N x → a ∈ N y → (N x).toFinset = (N y).toFinset) :
    count N (labels N) ≤ n := by
  rw [count_eq,labels_eq]
  calc
    _ ≤ ∑ _a : Fin n, 1*1 := by
      refine sum_le_sum fun a _ => Nat.mul_le_mul (one_class ?_) (one_class ?_)
      · intro x hx y hy
        exact (canonical_left N x y).mpr (h a x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      · intro x hx y hy
        rw [canonical_right,hs.column,hs.column]
        exact h a x y ((hs a x).mp (List.mem_toFinset.mp hx))
          ((hs a y).mp (List.mem_toFinset.mp hy))
    _ = n := by simp

theorem across_bound (S : Finset (Fin n)) : count (across S) (labels (across S)) ≤ n := by
  apply disjoint_bound
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [across,hx,hy]
  · intro a x y hx hy
    by_cases hs : a ∈ S <;> by_cases hu : x ∈ S <;> by_cases hv : y ∈ S <;>
      simp [across,hs,hu,hv] at hx hy ⊢

theorem separation {S : Finset (Fin n)} (hp : 3 ≤ p) (hs : S.card = p)
    (hm : p+1 ≤ Sᶜ.card) (c : ℕ) (hc : c*(4*p+2*rankScale 2 p) < Sᶜ.card-1) :
    let N := across S
    let Q := quota n (Arena.entries N) 2 p
    capacity N ≤ Q ∧ (generate N p).code.length ≤ Q*rate p ∧
      c*Q < (StoredDag.program (Sieve.Pinned.circuit N p)).code.length := by
  have hu := (within (N := across S) (by decide : 1 ≤ 2) hp).mpr
    ((across_bound S).trans ((Nat.le_succ _).trans
      (MomentLocal.quota_base n _ (by decide : 1 ≤ 2) hp).1))
  exact ⟨hu,(ready (StoredDag.no_loops S) (by omega : 0 < p) hu 3).2.2.1,
    StoredDag.gap hs hm c hc⟩

end DyadicRank.StoredQuot
