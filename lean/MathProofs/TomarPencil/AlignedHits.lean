import MathProofs.TomarPencil.CliqueCover

/-! A spread anchored on a parallel block either misses an aligned
subarray completely or uses exactly one of its rows. This works for
each of the nine aligned subarrays of a uniform design. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y : Finset P} {o : P} {l t : L} {R : Finset L}

omit [DecidableEq L] in
theorem weight_columns (S : T.Skeleton) (Y : Finset P) (l : L) :
    (∑ V ∈ S.cols, S.marksIn V Y l) = S.weight Y l := by
  let f (V : Finset P) := S.block l ∩ (V ∩ Y)
  have dis : (↑S.cols : Set (Finset P)).PairwiseDisjoint f :=
    fun _ a _ b k => Disjoint.mono (inter_subset_right.trans inter_subset_left)
      (inter_subset_right.trans inter_subset_left) (S.diff a b k)
  have eq : S.cols.biUnion f = S.block l ∩ S.painted Y := by
    ext x
    constructor
    · intro h
      obtain ⟨C,c,k⟩ := mem_biUnion.mp h
      obtain ⟨s,r⟩ := mem_inter.mp k
      exact mem_inter.mpr ⟨s,mem_inter.mpr ⟨S.subset c (mem_inter.mp r).1,(mem_inter.mp r).2⟩⟩
    intro h
    obtain ⟨s,r⟩ := mem_inter.mp h
    obtain ⟨C,⟨c,k⟩,_⟩ := S.paint_col r
    exact mem_biUnion.mpr ⟨C,c,mem_inter.mpr ⟨s,mem_inter.mpr ⟨k,(mem_inter.mp r).2⟩⟩⟩
  exact (card_biUnion dis).symm.trans (congrArg card eq)

theorem aligned_count (A : T.Subarray S.extra Y) (lines : ∀ V ∈ S.cols, S.Straight Y V o)
    (hr : R ∈ S.candidates) (a : o ∈ S.axisPts) (g : t ∈ S.bundle U o) (u : U ∈ S.cols)
    (k : t ∈ S.complete R) :
    S.weight Y t + 3 * (R ∩ A.rows).card = 3 := by
  have sectionSum (V) (v : V ∈ S.cols.erase U) : ∑ l ∈ R, S.marksIn V Y l = 2 := by
    obtain ⟨n,j⟩ := mem_erase.mp v
    obtain ⟨b,hb,m,i,w⟩ := S.one_per_column hr j
    have ne := S.split_axis hr u j n.symm a hb k g i w
    have modEq := (lines _ j).mod_three A j hb w
    rw [cost,ite_eq_right ne] at modEq
    have f := mark_sum hr A j hb i w
    omega
  have score (l) (i : l ∈ R) :
      S.weight Y l = 1 + 3 * (if l ∈ A.rows then 1 else 0) := by
    have z := (S.row_set hr).1 i
    split
    · rename_i h
      rw [S.full_row A h]
    rename_i h
    have b := S.partial_row A z h
    have e := S.row_mod A z
    omega
  have eq := sum_congr (s₁ := R) rfl (fun l _ => S.weight_columns Y l)
  rw [sum_comm,← add_sum_erase _ _ u,sum_congr (s₁ := S.cols.erase U) rfl sectionSum,
    sum_const,card_erase_of_mem u,S.cols_card,sum_congr rfl score,sum_add_distrib,← mul_sum,
    ← card_filter,filter_mem_eq_inter,sum_const,(S.row_set hr).2] at eq
  have base := mark_sum hr A u a k g
  simp only [smul_eq_mul] at eq
  omega

theorem hits_once (A : T.Subarray S.extra Y) (lines : ∀ V ∈ S.cols, S.Straight Y V o)
    (hr : R ∈ S.candidates) (a : o ∈ S.axisPts) (g : t ∈ S.anchors o)
    (k : t ∈ S.complete R) (zero : S.weight Y t = 0) : ∃! l, l ∈ R ∧ l ∈ A.rows := by
  obtain ⟨U,u,j⟩ := mem_biUnion.mp g
  have h := aligned_count A lines hr a j u k
  have eq : (R ∩ A.rows).card = 1 := by omega
  simpa only [card_eq_one_iff_existsUnique,mem_inter] using eq

theorem misses_array (A : T.Subarray S.extra Y) (lines : ∀ V ∈ S.cols, S.Straight Y V o)
    (hr : R ∈ S.candidates) (a : o ∈ S.axisPts) (g : t ∈ S.anchors o)
    (k : t ∈ S.complete R) (nz : S.weight Y t ≠ 0) : Disjoint R A.rows := by
  obtain ⟨U,u,j⟩ := mem_biUnion.mp g
  have h := aligned_count A lines hr a j u k
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

end TomarPencil.TD.Skeleton
