import MathProofs.DyadicRank.StoredCutCost
import MathProofs.DyadicRank.StoredDigit

/-! Compose costs using finite sums and products. The same finite
union of keys serves every later occurrence of a purchased family. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
open scoped Classical
variable {I K J : Type} [CommRing K] {U : Pool I} {a b : ℕ}

theorem total (s : Finset J) (f : J → Scalar I K) (h : ∀ i ∈ s, Can U a (f i)) :
    Can U (1+s.card*(a+1)) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K := K) U)
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))).raise (by omega)

theorem times (s : Finset J) (f : J → Scalar I K) (h : ∀ i ∈ s, Can U a (f i)) :
    Can U (1+s.card*(a+1)) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (K := K) U)
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i (mem_insert_self _ _)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj)))).raise (by omega)

theorem pool (U : Pool I) (s : Finset J) (P : J → Pool I → Prop) (c : J → ℕ)
    (up : ∀ j W W', W ⊆ W' → P j W → P j W')
    (buy : ∀ j ∈ s, ∃ W : Pool I, W.card ≤ c j ∧ P j (U ∪ W)) :
    ∃ W : Pool I, W.card ≤ ∑ j ∈ s, c j ∧ ∀ j ∈ s, P j (U ∪ W) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨X,hx,hp⟩ := buy i (mem_insert_self _ _)
    obtain ⟨Y,hy,hq⟩ := ih (fun j hj => buy j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    refine ⟨X ∪ Y,(card_union_le _ _).trans (Nat.add_le_add hx hy),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact up _ _ _ (union_subset_union (Subset.refl _) subset_union_left) hp
    · exact up _ _ _ (union_subset_union (Subset.refl _) subset_union_right) (hq j h)

theorem stock (s : Finset J) (f : J → Scalar I K) (h : ∀ j ∈ s, Can U a (f j)) :
    ∃ W : Pool I, W.card ≤ s.card*a ∧ ∀ j ∈ s, Can (U ∪ W) 0 (f j) := by
  simpa only [sum_const,Nat.nsmul_eq_mul] using
    pool U s (fun j V => Can V 0 (f j)) (fun _ => a)
      (fun _ _ _ hV hf => hf.mono hV le_rfl) (fun j hj => (h j hj).paid)

theorem constant (U : Pool I) {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b) (z : ZMod q) :
    Can U (4*b+1) (fun _ : I → DualNumber (ZMod q) =>
      algebraMap (ZMod q) (DualNumber (ZMod q)) z) := by
  refine ⟨StoredDigit.numeral b z.val,StoredDag.keys (StoredDigit.numeral b z.val),
    StoredDigit.simple _ _,?_,subset_union_right,StoredDigit.bound _ _⟩
  intro x
  rw [StoredDigit.numeral_eq x (z.val_lt.trans_le hq)]
  exact (map_natCast (algebraMap (ZMod q) (DualNumber (ZMod q))) z.val).symm.trans
    (congrArg _ (ZMod.natCast_zmod_val z))

end DyadicRank.StoredCut
