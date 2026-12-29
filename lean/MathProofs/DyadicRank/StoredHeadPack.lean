import MathProofs.DyadicRank.StoredHeadLayout

/-! No padding between candidate rows. The initial cursor table
holds absolute bit addresses, including those of empty rows. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n A k : ℕ} {d : Bank} {I : Type} [DecidableEq I]

theorem lay_spec (L : I → List (Fin n)) (is : List I)
    (hd : k+cells L is*bits n ≤ d.size) (ha : k+cells L is*bits n < 2^A) :
    let z := lay L is (addr A k) d
    Window k (k+cells L is*bits n) d z.1 ∧
    (∀ i ∈ is, Points z.1 (z.2.1 i) (L i)) ∧ z.2.2 = cells L is * stamp A n := by
  induction is generalizing d k with
  | nil =>
    simp only [lay,cells,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,by simp,by trivial⟩
  | cons i is ih =>
    have he : cells L (i::is) = (line (L i)).length + cells L is := by
      simp only [cells,List.map_cons,List.sum_cons]
    rw [he,add_mul,← Nat.add_assoc] at hd ha
    obtain ⟨hw,hr,hk,hc⟩ := write_spec (line (L i)) ((Nat.le_add_right _ _).trans hd)
      ((Nat.le_add_right _ _).trans_lt ha)
    obtain ⟨ht,hp,hf⟩ := ih (hd.trans_eq hw.size.symm) ha
    simp only [lay,hk,he,add_mul,← Nat.add_assoc]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (ht.widen (Nat.le_add_right _ _) le_rfl),?_,congrArg₂ Nat.add hc hf⟩
    intro j hj
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨k,rfl,preserve ht _ hr le_rfl⟩
    · rw [Function.update_of_ne e]
      exact hp j ((List.mem_cons.mp hj).resolve_left e)

end DyadicRank.StoredHead
