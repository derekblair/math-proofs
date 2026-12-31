import MathProofs.HasseJump.BagSelectLayout

/-! # Explicit lists from a layout, without enumerating all cuts

Generate subsets inside one block and a bounded number of vertices
anywhere. Allow false positives. The prefix itself is not needed by
this source, and a cut is never required to be listed just once.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n k b p : ℕ} {G : Fin n → Fin n → Bool}
  {C S : Area n} {L : Finset (Area n)}

def localSets (C : Area n) : ℕ → Finset (Area n)
  | 0 => {∅}
  | k+1 =>
    let R := localSets C k
    R ∪ C.biUnion (fun v => R.image (insert v))

theorem local_mem (sub : S ⊆ C) (sz : S.card ≤ k) : S ∈ localSets C k := by
  induction k generalizing S with
  | zero =>
    have eq : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    simp [eq,localSets]
  | succ k ih =>
    rw [localSets]
    rcases S.eq_empty_or_nonempty with eq | ⟨v,m⟩
    · exact mem_union_left _ (ih sub (by simp [eq]))
    have small : (S.erase v).card ≤ k := by have := card_erase_add_one m; omega
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,sub m,mem_image.mpr
      ⟨S.erase v,ih ((erase_subset _ _).trans sub) small,insert_erase m⟩⟩)

theorem local_card (C : Area n) (k : ℕ) : (localSets C k).card ≤ (C.card+1)^k := by
  induction k with
  | zero => simp [localSets]
  | succ k ih =>
    rw [localSets]
    refine (card_union_le _ _).trans ?_
    have le := card_biUnion_le_card_mul C (fun v => (localSets C k).image (insert v))
      ((C.card+1)^k) (fun _ _ => card_image_le.trans ih)
    exact (Nat.add_le_add ih le).trans_eq (by rw [pow_succ]; ring)

def offers (L : Finset (Area n)) (b k : ℕ) : Source n := fun _ =>
  options n (3*b) ∪ L.biUnion (fun C =>
    (localSets C k).biUnion fun T => (options n b).image (fun U => T ∪ U))

def listBound (n m p b k : ℕ) := (n+1)^(3*b) + m * ((p+1)^k * (n+1)^b)

theorem offers_card (size : ∀ C ∈ L, C.card ≤ p) (U : Area n) :
    (offers L b k U).card ≤ listBound n L.card p b k := by
  unfold offers listBound
  refine (card_union_le _ _).trans (Nat.add_le_add (options_card _ _) ?_)
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro C m
  have low := (local_card C k).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (size C m)) k)
  exact (card_biUnion_le_card_mul _ _ ((n+1)^b)
    (fun _ _ => card_image_le.trans (options_card _ _))).trans (Nat.mul_le_mul_right _ low)

theorem offers_mem (U : Area n) (near : Near L b S) (small : S.card ≤ k) :
    S ∈ offers L b k U := by
  rcases near with low | ⟨C,m,low⟩
  · exact mem_union_left _ (option_mem low)
  have hit : S ∩ C ∈ localSets C k :=
    local_mem inter_subset_right ((card_le_card inter_subset_left).trans small)
  refine mem_union_right _ (mem_biUnion.mpr ⟨C,m,mem_biUnion.mpr ⟨_,hit,
    mem_image.mpr ⟨S \ C,option_mem low,?_⟩⟩⟩)
  ext v
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem Layout.supplies (tree : Layout G b L univ) (k : ℕ) (vs : List (Fin n)) :
    Along (Supplies G k (offers L b k) (Linked G)) vs := by
  have step (U) : Supplies G k (offers L b k) (Linked G) U :=
    fun _ _ sz good => offers_mem U (tree.near good) sz
  induction vs with
  | nil => exact step ∅
  | cons v vs ih => exact ⟨step _,ih⟩

end HasseJump.Frontier.Detour.Select
