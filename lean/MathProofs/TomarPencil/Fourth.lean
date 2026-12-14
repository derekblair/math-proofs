import MathProofs.TomarPencil.Concentration
import MathProofs.TomarPencil.Weights
import MathProofs.TomarPencil.Endpoints

/-! Sharing a line in three distinct closed planes forces a fourth one.
Their four complements of that line partition the remaining 36 arc points. -/
namespace TomarPencil.Arc
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L} {X Y Z R : Finset P}

theorem inter_size (hX : A.Closed X) (hY : A.Closed Y) (ne : X ≠ Y) :
    (X ∩ Y).card = 4 := by
  have k : ¬ Y ⊆ X := fun h => ne (eq_of_subset_of_card_le h (by rw [hX.size,hY.size])).symm
  obtain ⟨p,hp,hn⟩ := not_subset.mp k
  let S := (A.pencil p).filter fun l => A.block l ⊆ Y
  have h : S.card = 4 := inside_at hY hp
  have u (x) (hx : x ∈ X ∩ Y) : ∃! l, l ∈ S ∧ x ∈ A.pts l := by
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have n : x ≠ p := by rintro rfl; contradiction
    obtain ⟨l,⟨hl,a⟩,v⟩ := A.pencil_hit (hX.sub hx) n
    obtain ⟨hs,b⟩ := A.mem_pencil.mp hl
    have two : 1 < (A.pts l ∩ Y).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨a,hy⟩,p,mem_inter.mpr ⟨b,hp⟩,n⟩
    exact ⟨l,⟨mem_filter.mpr ⟨hl,hY.close _ hs two⟩,a⟩,fun _ t => v _ ⟨(mem_filter.mp t.1).1,t.2⟩⟩
  have v (l) (hl : l ∈ S) : (A.pts l ∩ (X ∩ Y)).card = 1 := by
    obtain ⟨hs,b⟩ := A.mem_pencil.mp (mem_filter.mp hl).1
    have e : A.pts l ∩ (X ∩ Y) = A.pts l ∩ X := by
      apply Subset.antisymm (inter_subset_inter_left inter_subset_left)
      intro x hx
      obtain ⟨a,c⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨a,mem_inter.mpr ⟨c,(mem_filter.mp hl).2 (A.mem_block.mpr ⟨a,hX.sub c⟩)⟩⟩
    rw [e,A.trace_one hX hs (fun t => hn (t (A.mem_block.mpr ⟨b,hY.sub hp⟩)))]
  have w := sum_hits S A.pts (X ∩ Y) 1 u v
  rw [h,mul_one] at w
  exact w.symm

theorem small_inter (hX : A.Closed X) (hY : A.Closed Y) (ne : X ≠ Y) :
    (X ∩ Y).card ≤ 4 := le_of_eq (inter_size hX hY ne)

theorem meet_eq (hX : A.Closed X) (hY : A.Closed Y) (ne : X ≠ Y)
    (n : R.card = 4) (a : R ⊆ X) (b : R ⊆ Y) : X ∩ Y = R :=
  (eq_of_subset_of_card_le (subset_inter a b) (by rw [n]; exact small_inter hX hY ne)).symm

/-- All four traces add up to the trace on K plus three copies of the common line.
This congruence forces the fourth set to be closed. -/
theorem fourth (hX : A.Closed X) (hY : A.Closed Y) (hZ : A.Closed Z)
    (n : R.card = 4) (a : R ⊆ X) (xy : X ∩ Y = R) (xz : X ∩ Z = R) (yz : Y ∩ Z = R) :
    ∃ W, A.Closed W ∧ X ∩ W = R ∧ Y ∩ W = R ∧ Z ∩ W = R ∧ X ∪ Y ∪ Z ∪ W = A.K := by
  let S := X ∪ Y ∪ Z
  let W := R ∪ (A.K \ S)
  have rk := Subset.trans a hX.sub
  have sub : W ⊆ A.K := union_subset rk sdiff_subset
  have all : S ∪ W = A.K := by
    have sk : S ⊆ A.K := union_subset (union_subset hX.sub hY.sub) hZ.sub
    exact Subset.antisymm (union_subset sk sub) (by
      intro x hx
      by_cases h : x ∈ S
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)))
  have sw : S ∩ W = R := by
    ext x
    have t : x ∈ R → x ∈ S := fun h => mem_union_left _ (mem_union_left _ (a h))
    simp only [W,mem_inter,mem_union,mem_sdiff]; tauto
  have xw (T) (hs : T ⊆ S) (ht : R ⊆ T) : T ∩ W = R := by
    apply Subset.antisymm
    · rw [← sw]; exact inter_subset_inter_right hs
    exact subset_inter ht subset_union_left
  have uz : (X ∪ Y) ∩ Z = R := by rw [union_inter_distrib_right,xz,yz,union_idempotent]
  have size : W.card = 13 := by
    have s := card_union_add_card_inter X Y
    have t := card_union_add_card_inter (X ∪ Y) Z
    have u := card_union_add_card_inter S W
    rw [all,sw,A.size,n] at u
    rw [xy,n,hX.size,hY.size] at s
    rw [uz,n,hZ.size] at t
    unfold S at u; omega
  refine ⟨W,⟨sub,size,?_⟩,xw X (by unfold S; grind) a,
    xw Y (by unfold S; grind) (by rw [← xy]; exact inter_subset_right),
    xw Z subset_union_right (by rw [← xz]; exact inter_subset_right),all⟩
  intro l hl ht
  have add (U V : Finset P) (e : U ∩ V = R) :
      (A.pts l ∩ (U ∪ V)).card + (A.pts l ∩ R).card =
        (A.pts l ∩ U).card + (A.pts l ∩ V).card := by
    have k := card_union_add_card_inter (A.pts l ∩ U) (A.pts l ∩ V)
    rw [← inter_union_distrib_left,show (A.pts l ∩ U) ∩ (A.pts l ∩ V) = A.pts l ∩ R by
      rw [← e]; ext x; simp only [mem_inter]; tauto] at k
    exact k
  have i := add X Y xy
  have j := add _ _ uz
  have k := add _ _ sw
  rw [all,A.four _ hl] at k
  rw [A.trace_weight hX hl,A.trace_weight hY hl] at i
  rw [A.trace_weight hZ hl] at j
  unfold S at k
  have m : A.pts l ∩ W ⊆ A.block l := inter_subset_inter_left sub
  have le := card_le_card m
  rw [A.block_card hl] at le
  have eq := eq_of_subset_of_card_le m (by rw [A.block_card hl]; omega)
  rw [← eq]; exact inter_subset_right

end TomarPencil.Arc
