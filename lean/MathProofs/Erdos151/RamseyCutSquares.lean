import MathProofs.Erdos151.RamseyCutMissTriple
import MathProofs.Erdos151.RamseyDoubleSquare

/-! Two disjoint four-cycles with no edges between them would
need 28 distinct exterior neighbors if deleting the closed
neighborhoods at three vertices of the second leaves 83 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks

variable {A : SimpleGraph Point} {U B : Finset Point} {x : Point}

private theorem square_opposite (h : Thin A univ 8) (n : B.card = 4)
    (inside : ∀ b ∈ B, 2 ≤ (neighborsIn A B b).card) (i : x ∈ B) :
    (neighborsIn A B x).card = 2 ∧
      ∃ y ∈ B, y ≠ x ∧ ¬ A.Adj x y ∧ 2 ≤ (label A univ x y).card := by
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < (neighborsIn A B x).card by
    have := inside x i
    omega)
  obtain ⟨m,e⟩ := mem_neighbors.mp j
  obtain ⟨y,k,ne⟩ := exists_mem_ne (show 1 < (neighborsIn A B v).card from inside v m) x
  obtain ⟨p,f⟩ := mem_neighbors.mp k
  have no := h.tf (mem_univ v) (mem_univ x) (mem_univ y) e.symm f
  let R := B \ {x,y}
  have pair : ({x,y} : Finset Point) ⊆ B := insert_subset i (singleton_subset_iff.mpr p)
  have size : R.card = 2 := by
    unfold R
    rw [card_sdiff_of_subset pair,n,card_pair_eq_two_iff.mpr ne.symm]
  have first : neighborsIn A B x = R := by
    refine eq_of_subset_of_card_le ?_ (size.le.trans (inside x i))
    intro z t
    obtain ⟨b,a⟩ := mem_neighbors.mp t
    refine mem_sdiff.mpr ⟨b,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact a.ne rfl
    exact no a
  have second : neighborsIn A B y = R := by
    refine eq_of_subset_of_card_le ?_ (size.le.trans (inside y p))
    intro z t
    obtain ⟨b,a⟩ := mem_neighbors.mp t
    refine mem_sdiff.mpr ⟨b,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact no a.symm
    exact a.ne rfl
  refine ⟨by rw [first,size],y,p,ne,no,size.ge.trans (card_le_card ?_)⟩
  intro z t
  exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (first.symm.subset t)).2,
    (mem_neighbors.mp (second.symm.subset t)).2⟩

private theorem square_exits (h : Thin A univ 8) (n : B.card = 4)
    (inside : ∀ b ∈ B, 2 ≤ (neighborsIn A B b).card) (i : x ∈ B)
    (degree : (neighborsIn A univ x).card = 6) (apart : ∀ u ∈ U, ¬ A.Adj x u) :
    4 ≤ (neighborsIn A (univ \ (B ∪ U)) x).card := by
  have sub : neighborsIn A (B ∪ U) x ⊆ neighborsIn A B x := by
    intro z j
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    exact mem_neighbors.mpr ⟨(mem_union.mp m).resolve_right (fun k => apart z k e),e⟩
  have := (card_le_card sub).trans (square_opposite h n inside i).1.le
  have split := links_split (G := A) (U := {x})
    (show Disjoint (univ \ (B ∪ U)) (B ∪ U) from sdiff_disjoint)
  rw [sdiff_union_of_subset (subset_univ _)] at split
  simp only [links,sum_singleton] at split
  omega

theorem no_cut_squares (h : Thin A univ 8) (sep : Disjoint U B)
    (nu : U.card = 4) (nb : B.card = 4)
    (du : ∀ x ∈ U, (neighborsIn A univ x).card = 6)
    (db : ∀ x ∈ B, (neighborsIn A univ x).card = 6)
    (iu : ∀ x ∈ U, 2 ≤ (neighborsIn A U x).card)
    (ib : ∀ x ∈ B, 2 ≤ (neighborsIn A B x).card)
    (apart : ∀ u ∈ U, ∀ b ∈ B, ¬ A.Adj u b)
    (good : 3 ≤ (B.filter fun b => mass A (dual A univ b) = 166).card) : False := by
  let T := B.filter fun b => mass A (dual A univ b) = 166
  let R := univ \ (U ∪ B)
  have sub : T ⊆ B := filter_subset _ _
  have unique (u) (i : u ∈ U) (b) (j : b ∈ T) : ¬ (label A univ b u).Nonempty := by
    obtain ⟨m,cut⟩ := mem_filter.mp j
    obtain ⟨y,k,ne,no,two⟩ := (square_opposite h nb ib m).2
    have diff (v) (l : v ∈ B) : u ≠ v := fun eq => disjoint_left.mp sep i (eq.symm ▸ l)
    intro common
    have := CutMissTriple.at_most_one h cut (db b m) (db y k) (du u i) no
      (fun e => apart u i b m e.symm) (fun e => apart u i y k e.symm)
      ne (diff b m) (diff y k) common
    omega
  have upper (z) (a : z ∈ R) : (neighborsIn A (U ∪ T) z).card ≤ 1 := by
    have out := (mem_sdiff.mp a).2
    have left := four_exterior h nu (fun u i => (du u i).le) iu
      (x := z) (fun i => out (mem_union_left _ i))
    have right := four_exterior h nb (fun b j => (db b j).le) ib
      (x := z) (fun j => out (mem_union_right _ j))
    apply card_le_one_iff.mpr
    intro v w i j
    obtain ⟨p,e⟩ := mem_neighbors.mp i
    obtain ⟨q,f⟩ := mem_neighbors.mp j
    rcases mem_union.mp p with l|l <;> rcases mem_union.mp q with r|r
    · exact card_le_one_iff.mp left (mem_neighbors.mpr ⟨l,e⟩) (mem_neighbors.mpr ⟨r,f⟩)
    · exact (unique v l w r ⟨z,mem_label.mpr ⟨mem_univ _,f.symm,e.symm⟩⟩).elim
    · exact (unique w r v l ⟨z,mem_label.mpr ⟨mem_univ _,e.symm,f.symm⟩⟩).elim
    exact card_le_one_iff.mp right (mem_neighbors.mpr ⟨sub l,e⟩) (mem_neighbors.mpr ⟨sub r,f⟩)
  have lower (z) (a : z ∈ U ∪ T) : 4 ≤ (neighborsIn A R z).card := by
    rcases mem_union.mp a with i|j
    · exact square_exits h nu iu i (du z i) (apart z i)
    unfold R
    rw [union_comm U B]
    exact square_exits h nb ib (sub j) (db z (sub j)) (fun u i e => apart u i z (sub j) e.symm)
  have low := sum_le_sum lower
  have high := sum_le_sum upper
  rw [sum_const,smul_eq_mul,card_union_of_disjoint (sep.mono_right sub),nu,← links,
    links_flip] at low
  rw [sum_const,smul_eq_mul,mul_one,← links] at high
  have size : R.card = 26 := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint sep,nu,nb]
  change 3 ≤ T.card at good
  omega

end Erdos151.MarkSums.TripleBlocks
