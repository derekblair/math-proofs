import URMSignedRank
import MathProofs.URMTreewidth.Certificate

namespace URMTreewidth.Batches
open Finset
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {M S : Finset (Sym2 V)}

noncomputable def available (G : SimpleGraph V) (M : Finset (Sym2 V)) :=
  M.filter (IsBridgeIn G (satVerts M))

omit [Fintype V] in
theorem remainder (h : IsMatching G M) (sub : S ⊆ M) :
    satVerts (M \ S) = satVerts M \ satVerts S := by
  have d := h.disjoint_satVerts_sdiff sub
  have u : satVerts S ∪ satVerts (M \ S) = satVerts M := by
    rw [← satVerts_union,union_sdiff_of_subset sub]
  ext x
  rw [mem_sdiff,← u,mem_union]
  exact ⟨fun hx => ⟨Or.inr hx, fun e => disjoint_left.mp d e hx⟩,
    fun hx => hx.1.resolve_left hx.2⟩

theorem peel (h : IsMatching G M) (sub : S ⊆ available G M) :
    IsUniquelyRestricted G (M \ S) ↔ IsUniquelyRestricted G M := by
  refine ⟨fun hu => ⟨h,fun N hn => ?_⟩,fun hu => hu.subset sdiff_subset⟩
  have sm : S ⊆ M := sub.trans (filter_subset _ _)
  have sn : S ⊆ N := by
    intro e he
    exact bridge_mem_every_perfectMatching ⟨h,rfl⟩ (sm he) (mem_filter.mp (sub he)).2 hn
  have eq : N \ S = M \ S := hu.2 _ ⟨hn.1.subset sdiff_subset,by
    rw [remainder hn.1 sn,hn.2,remainder h sm]⟩
  exact (union_sdiff_of_subset sn).symm.trans
    ((congrArg (S ∪ ·) eq).trans (union_sdiff_of_subset sm))

/-- Expand the tree of ordered simultaneous bridge deletions. A nonempty
unfinished remainder contributes nothing when fuel runs out. -/
noncomputable def total (G : SimpleGraph V) : ℕ → Finset (Sym2 V) → ℤ
  | 0, M => if M = ∅ then 1 else 0
  | k+1, M => if M = ∅ then 1 else
      ∑ S ∈ (available G M).powerset.erase ∅, -(-1 : ℤ)^S.card * total G k (M \ S)

theorem cancellation (h : IsMatching G M) (k : ℕ) (fuel : M.card ≤ k) :
    total G k M = if IsUniquelyRestricted G M then 1 else 0 := by
  induction k generalizing M with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    simp [e,total,IsUniquelyRestricted.empty]
  | succ k ih =>
    by_cases em : M = ∅
    · simp [em,total,IsUniquelyRestricted.empty]
    rw [total,if_neg em]
    have step (S) (hs : S ∈ (available G M).powerset.erase ∅) :
        total G k (M \ S) = if IsUniquelyRestricted G M then 1 else 0 := by
      obtain ⟨ne,hs'⟩ := mem_erase.mp hs
      have sub := mem_powerset.mp hs'
      have sm : S ⊆ M := sub.trans (filter_subset _ _)
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      rw [ih (h.subset sdiff_subset) (by rw [card_sdiff_of_subset sm]; omega),peel h sub]
    rw [sum_congr rfl (fun S hs => congrArg (-(-1 : ℤ)^S.card * ·) (step S hs)),← sum_mul]
    split
    · rename_i hu
      have ne : (satVerts M).Nonempty := by
        obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr em
        induction e using Sym2.ind with
        | _ u v => exact ⟨u,mem_satVerts.mpr ⟨_,he,by simp⟩⟩
      obtain ⟨e,he,hb⟩ := kotzig_bridge ⟨h,rfl⟩ hu.2 ne
      rw [mul_one]
      exact URMSignedRank.nonemptyBatch _ ⟨e,mem_filter.mpr ⟨he,hb⟩⟩
    · exact mul_zero _

end URMTreewidth.Batches
#print axioms URMTreewidth.Batches.remainder
#print axioms URMTreewidth.Batches.peel
#print axioms URMTreewidth.Batches.cancellation
