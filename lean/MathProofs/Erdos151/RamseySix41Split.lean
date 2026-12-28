import MathProofs.Erdos151.RamseySix41Frame

/-! Recover the three disjoint edges from the degrees. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

private theorem last_edge (p : SixBudget A L)
    (i : x ∈ blank L) (j : f ∈ blank L) (k : y ∈ blank L) (m : l ∈ blank L)
    (xf : A.Adj x f) (yl : A.Adj y l)
    (xy : x ≠ y) (xl : x ≠ l) (fy : f ≠ y) (fl : f ≠ l)
    (leaf : ∀ z ∈ blank L, z ≠ x → z ≠ y → deg A L z = 1)
    (left : ∀ z ∈ blank L, A.Adj x z → z = f ∨ z = y)
    (right : ∀ z ∈ blank L, A.Adj y z → z = l ∨ z = x) :
    ∃ u v, Frame A L x f y l u v := by
  let T : Finset Point := {x,f,y,l}
  have sub : T ⊆ blank L := insert_subset i (insert_subset j (pair_inside k m))
  have size : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (by simp [xf.ne,xy,xl]),card_insert_of_notMem
      (by simp [fy,fl]),card_pair_eq_two_iff.mpr yl.ne]
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (show (blank L \ T).card = 2 by
    rw [card_sdiff_of_subset sub,p.six,size])
  have out (w) (e : w = u ∨ w = v) : w ∈ blank L ∧ w ≠ x ∧ w ≠ f ∧ w ≠ y ∧ w ≠ l := by
    have h : w ∈ blank L \ T := by rw [eq,mem_insert,mem_singleton]; exact e
    simpa only [T,mem_sdiff,mem_insert,mem_singleton,not_or] using h
  obtain ⟨h,ux,uf,uy,ul⟩ := out u (.inl rfl)
  obtain ⟨h',vx,_,vy,_⟩ := out v (.inr rfl)
  have lf := leaf f j xf.ne.symm fy
  have ll := leaf l m xl.symm yl.ne.symm
  have lu := leaf u h ux uy
  obtain ⟨w,r⟩ := card_pos.mp (show 0 < (neighborsIn A (blank L) u).card from lu.ge)
  obtain ⟨n,e⟩ := mem_neighbors.mp r
  have rest : w ∈ blank L \ T := by
    refine mem_sdiff.mpr ⟨n,?_⟩
    simp only [T,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact (left _ h e.symm).elim uf uy
    · exact ux (card_le_one_iff.mp lf.le (mem_neighbors.mpr ⟨h,e.symm⟩)
        (mem_neighbors.mpr ⟨i,xf.symm⟩))
    · exact (right _ h e.symm).elim ul ux
    exact uy (card_le_one_iff.mp ll.le (mem_neighbors.mpr ⟨h,e.symm⟩)
      (mem_neighbors.mpr ⟨k,yl.symm⟩))
  rw [eq,mem_insert,mem_singleton] at rest
  have same := rest.resolve_left e.ne.symm
  refine ⟨u,v,?_,xf,yl,by rwa [← same],?_⟩
  · rw [← sdiff_union_of_subset sub,eq]
    ext z
    simp only [T,mem_union,mem_insert,mem_singleton]
    tauto
  intro z s
  simp only [mem_insert,mem_singleton] at s
  rcases s with rfl|rfl|rfl|rfl
  · exact lf
  · exact ll
  · exact lu
  exact leaf v h' vx vy

theorem high_frame (p : SixBudget A L) (q : mass A (blank L) = 8)
    (i : x ∈ blank L) (k : y ∈ blank L) (e : A.Adj x y)
    (dx : 2 ≤ deg A L x) (dy : 2 ≤ deg A L y) :
    ∃ f l u v, Frame A L x f y l u v := by
  have line := leaf_degrees p q i k e dx dy
  have other {z w : Point} (m : z ∈ blank L) (n : w ∈ blank L) (edge : A.Adj z w)
      (high : 2 ≤ deg A L z) :
      ∃ t ∈ blank L, A.Adj z t ∧ t ≠ w ∧ (∀ r ∈ blank L, A.Adj z r → r = t ∨ r = w) := by
    obtain ⟨t,j,h⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w} : Finset Point).card < (neighborsIn A (blank L) z).card by
        rw [card_singleton]; exact high)
    have diff : t ≠ w := fun g => h (mem_singleton.mpr g)
    have eq := eq_of_subset_of_card_le (pair_inside j (mem_neighbors.mpr ⟨n,edge⟩))
      (by rw [card_pair_eq_two_iff.mpr diff]; have := line z m; split at this <;> omega)
    refine ⟨t,(mem_neighbors.mp j).1,(mem_neighbors.mp j).2,diff,?_⟩
    intro r s a
    have u : r ∈ neighborsIn A (blank L) z := mem_neighbors.mpr ⟨s,a⟩
    rwa [← eq,mem_insert,mem_singleton] at u
  obtain ⟨f,j,xf,fy,left⟩ := other i k e dx
  obtain ⟨l,m,yl,lx,right⟩ := other k i e.symm dy
  have fl : f ≠ l := by
    rintro rfl
    exact p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e xf yl
  refine ⟨f,l,last_edge p i j k m xf yl e.ne lx.symm fy fl ?_ left right⟩
  intro z n zx zy
  simpa only [mem_insert,mem_singleton,zx,zy,or_self,if_false,add_zero] using line z n


theorem low_frame (p : SixBudget A L) (q : mass A (blank L) = 6) :
    ∃ x f y l u v, Frame A L x f y l u v := by
  have one (w) (n : w ∈ blank L) := all_leaves p q n
  have pick (z) (m : z ∈ blank L) :
      ∃ w ∈ blank L, A.Adj z w ∧ (∀ t ∈ blank L, A.Adj z t → t = w) := by
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (neighborsIn A (blank L) z).card from (one z m).ge)
    exact ⟨w,(mem_neighbors.mp j).1,(mem_neighbors.mp j).2,
      fun _ i e => card_le_one_iff.mp (one z m).le (mem_neighbors.mpr ⟨i,e⟩) j⟩
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (blank L).card by rw [p.six]; decide)
  obtain ⟨f,j,xf,left⟩ := pick x i
  obtain ⟨y,k,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,f} : Finset Point).card < (blank L).card by
      rw [card_pair_eq_two_iff.mpr xf.ne,p.six]; decide)
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨l,m,yl,right⟩ := pick y k
  have xl : x ≠ l := fun eq => n.2 (left y k (by rw [eq]; exact yl.symm))
  have fl : f ≠ l := fun eq => n.1 (card_le_one_iff.mp (one f j).le
    (mem_neighbors.mpr ⟨k,by rw [eq]; exact yl.symm⟩) (mem_neighbors.mpr ⟨i,xf.symm⟩))
  exact ⟨x,f,y,l,last_edge p i j k m xf yl n.1.symm xl n.2.symm fl
    (fun z h _ _ => one z h) (fun t h g => .inl (left t h g))
    (fun t h g => .inl (right t h g))⟩

end Erdos151.MarkSums.SixBlanks.PairCut
