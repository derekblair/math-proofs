import MathProofs.Erdos151.RamseyLowLoad

/-! Five blanks and six full private groups leave no blank contacts
for larger labels. Two copies of a triple would then be isolated
inside its three marks. The positive vertices induce a matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem full_silent (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24)
    {x : Point} (large : 2 ≤ (L x).card) : Silent A L x := by
  have out : x ∉ blank L ∪ once L := by
    simp only [mem_union,blank,mem_filter,mem_once]
    omega
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (parts L).2).1
  have upper := links_mono (G := A) (U := blank L)
    (subset_univ (insert x (blank L ∪ once L)))
  rw [links_flip A univ] at upper
  have cap := sum_le_sum (s := blank L) (fun y _ => h.thin.deg (mem_univ y))
  rw [sum_const,smul_eq_mul,t] at cap
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at low
  change 4 ≤ mass A (blank L) at low
  have cost (a : Fin 6) (_ : a ∈ univ) : 6 ≤ links A (group L a) (blank L) := by
    rw [links_flip]
    have := h.full_contacts (h.private_full p a)
    omega
  have all := sum_le_sum cost
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← links_groups (group_partition L)] at all
  change 36 ≤ links A (once L) (blank L) at all
  change links A (blank L) univ ≤ 40 at cap
  have eq : links A (insert x (blank L ∪ once L)) (blank L) =
      (neighborsIn A (blank L) x).card + links A (blank L ∪ once L) (blank L) := by
    unfold links
    rw [sum_insert out]
  rw [eq,links_add dis,links_self] at upper
  unfold Silent
  omega

/-- Deleting both copies drops the cap from six to four and removes
only two vertices. Even the blanks and private groups alone number 17. -/
theorem unique_full_triple (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24)
    {K : Label} (three : K.card = 3) : (cls L K).card ≤ 1 := by
  let S := Frozen.inside L K
  have th : Thin A S 6 := by
    refine ⟨(h.thin.restrict (subset_univ S)).tf,?_⟩
    intro I sub ind
    have inc : I.biUnion L ⊆ K := by
      intro a i
      obtain ⟨x,j,u⟩ := mem_biUnion.mp i
      exact mem_inside.mp (sub j) u
    have := card_le_card inc
    have := h.marks I ind
    omega
  have big : 17 ≤ S.card := by
    have sub : blank L ∪ K.biUnion (group L) ⊆ S := by
      intro z i
      apply mem_inside.mpr
      rcases mem_union.mp i with b|g
      · rw [card_eq_zero.mp (mem_filter.mp b).2]
        exact empty_subset _
      obtain ⟨a,m,u⟩ := mem_biUnion.mp g
      rw [(mem_filter.mp u).2]
      exact singleton_subset_iff.mpr m
    have dis : Disjoint (blank L) (K.biUnion (group L)) := by
      apply disjoint_left.mpr
      intro z i j
      obtain ⟨a,_,u⟩ := mem_biUnion.mp j
      exact disjoint_left.mp (blank_disjoint L a) i u
    have pairs : (↑K : Set (Fin 6)).PairwiseDisjoint (group L) :=
      fun _ _ _ _ ne => groups_disjoint ne
    have size := card_le_card sub
    rw [card_union_of_disjoint dis,t,card_biUnion pairs,
      sum_congr rfl (fun a _ => h.private_full p a),sum_const,smul_eq_mul,three] at size
    exact size
  have isolated (x) (i : x ∈ cls L K) (z) (m : z ∈ S) (e : A.Adj x z) : False := by
    have lab := mem_cls.mp i
    have no := full_silent h t p (x := x) (by rw [lab,three]; decide)
    have zero : (L z).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a u
      exact disjoint_left.mp (h.apart _ _ e) (lab.symm.subset (mem_inside.mp m u)) u
    have b : z ∈ blank L := mem_filter.mpr ⟨mem_univ _,zero⟩
    have pos := card_pos.mpr (show (neighborsIn A (blank L) x).Nonempty from
      ⟨z,mem_neighbors.mpr ⟨b,e⟩⟩)
    unfold Silent at no
    omega
  by_contra! many
  obtain ⟨x,i,y,j,ne⟩ := one_lt_card.mp many
  have mx : x ∈ S := mem_inside.mpr (mem_cls.mp i).subset
  have my : y ∈ S := mem_inside.mpr (mem_cls.mp j).subset
  have r : y ∈ dual A S x := mem_dual.mpr ⟨my,ne.symm,isolated x i y my⟩
  have sub : (S.erase x).erase y ⊆ dual A (dual A S x) y := by
    intro z m
    obtain ⟨zy,v⟩ := mem_erase.mp m
    obtain ⟨zx,u⟩ := mem_erase.mp v
    exact mem_dual.mpr ⟨mem_dual.mpr ⟨u,zx,isolated x i z u⟩,zy,isolated y j z u⟩
  have size := (edge_bounds 4 (by decide) (((th.away mx).away r).restrict sub)).1
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,my⟩),card_erase_of_mem mx] at size
  change S.card - 1 - 1 < 14 at size
  omega

theorem matching_weight (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24) :
    weighted A (fun x => extra (L x).card) ≤ 20 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  have large (x) (i : x ∈ U) : 3 ≤ (L x).card := by
    have pos : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have no : (L x).card ≠ 2 := by
      intro e
      have hit : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,e⟩
      rw [h.five_blanks t (h.private_full p)] at hit
      exact notMem_empty _ hit
    omega
  have each (x) (i : x ∈ U) : w x * Heavy.load A w U x ≤ 4 := by
    let K : Label := univ \ L x
    have size : K.card = 6 - (L x).card := by
      rw [show K = univ \ L x from rfl,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin]
    have lx := large x i
    have same (y) (j : y ∈ neighborsIn A U x) : L y = K ∧ (L y).card = 3 := by
      obtain ⟨m,e⟩ := mem_neighbors.mp j
      have sub : L y ⊆ K := fun a u =>
        mem_sdiff.mpr ⟨mem_univ _,fun v => disjoint_left.mp (h.apart _ _ e) v u⟩
      have := card_le_card sub
      have := large y m
      exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
    by_cases empty : neighborsIn A U x = ∅
    · simp [Heavy.load,empty]
    obtain ⟨y,j⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have three : K.card = 3 := by rw [← (same y j).1]; exact (same y j).2
    have sub : neighborsIn A U x ⊆ cls L K := fun z u => mem_cls.mpr (same z u).1
    have bound := (card_le_card sub).trans (unique_full_triple h t p three)
    have two (z) (m : z ∈ neighborsIn A U x) : w z = 2 := by
      change (L z).card - 1 = 2
      rw [(same z m).2]
    have wx : w x = 2 := by change (L x).card - 1 = 2; omega
    rw [wx,Heavy.load,sum_congr rfl two,sum_const,smul_eq_mul]
    omega
  have total := sum_le_sum each
  have size : U.card = 5 := by
    change (supportOf (fun x => extra (L x).card)).card = 5
    rw [LowPairs.extra_support,t,p]
  rw [sum_const,smul_eq_mul,size] at total
  change weighted A w ≤ 20
  rw [← Heavy.restrict_total]
  exact total

end Erdos151.MarkSums
