import MathProofs.Erdos151.RamseyCutSquares

/-! Three degree-six vertices occupy at least fifteen places with
their neighbors. A separated square whose four deletions attain
83 edges needs another twenty places. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple

variable {A : SimpleGraph Point} {U B : Finset Point} {x y : Point}

private abbrev closedSet (A : SimpleGraph Point) (x : Point) :=
  insert x (neighborsIn A univ x)

private theorem overlap (h : Thin A univ 8) (ne : x ≠ y)
    (dx : (neighborsIn A univ x).card = 6) (dy : (neighborsIn A univ y).card = 6) :
    (closedSet A x ∩ closedSet A y).card ≤ 2 := by
  by_cases e : A.Adj x y
  · refine (card_le_card ?_).trans (card_pair_eq_two_iff.mpr ne).le
    intro w m
    obtain ⟨i,j⟩ := mem_inter.mp m
    rcases mem_insert.mp i with a|a
    · exact mem_insert.mpr (.inl a)
    rcases mem_insert.mp j with b|b
    · exact mem_insert.mpr (.inr (mem_singleton.mpr b))
    exact (h.tf (mem_univ x) (mem_univ y) (mem_univ w) e
      (mem_neighbors.mp a).2 (mem_neighbors.mp b).2).elim
  have sub : closedSet A x ∩ closedSet A y ⊆ label A univ x y := by
    intro w m
    obtain ⟨i,j⟩ := mem_inter.mp m
    rcases mem_insert.mp i with a|a
    · subst w
      exact (e (mem_neighbors.mp ((mem_insert.mp j).resolve_left ne)).2.symm).elim
    rcases mem_insert.mp j with b|b
    · subst w
      exact (e (mem_neighbors.mp a).2).elim
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp a).2,(mem_neighbors.mp b).2⟩
  have := LowPairs.common h ne dx.le dy.le (by decide)
  have := card_le_card sub
  omega

private theorem room (h : Thin A univ 8) (n : U.card = 3)
    (du : ∀ x ∈ U, (neighborsIn A univ x).card = 6) :
    15 ≤ (U.biUnion (closedSet A)).card := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp n
  have i : x ∈ U := by rw [eq]; simp
  have j : y ∈ U := by rw [eq]; simp
  have k : z ∈ U := by rw [eq]; simp
  have seven (w) (m : w ∈ U) : (closedSet A w).card = 7 := by
    have out : w ∉ neighborsIn A univ w := fun r => (mem_neighbors.mp r).2.ne rfl
    rw [closedSet,card_insert_of_notMem out,du w m]
  have sub : closedSet A x ∪ closedSet A y ∪ closedSet A z ⊆ U.biUnion (closedSet A) := by
    intro v m
    rcases mem_union.mp m with a|a
    · rcases mem_union.mp a with b|b
      · exact mem_biUnion.mpr ⟨x,i,b⟩
      exact mem_biUnion.mpr ⟨y,j,b⟩
    exact mem_biUnion.mpr ⟨z,k,a⟩
  have cap : ((closedSet A x ∪ closedSet A y) ∩ closedSet A z).card ≤ 4 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add (overlap h xz (du x i) (du z k))
      (overlap h yz (du y j) (du z k)))
  have := card_union_add_card_inter (closedSet A x ∪ closedSet A y) (closedSet A z)
  have := card_union_add_card_inter (closedSet A x) (closedSet A y)
  have := overlap h xy (du x i) (du y j)
  have := seven x i
  have := seven y j
  have := seven z k
  have := card_le_card sub
  omega

set_option maxHeartbeats 800000 in
theorem no_square (h : Thin A univ 8) (sep : Disjoint U B)
    (nu : U.card = 3) (nb : B.card = 4)
    (du : ∀ x ∈ U, (neighborsIn A univ x).card = 6)
    (db : ∀ x ∈ B, (neighborsIn A univ x).card = 6)
    (inside : ∀ b ∈ B, 2 ≤ (neighborsIn A B b).card)
    (apart : ∀ b ∈ B, ∀ u ∈ U, ¬ A.Adj b u)
    (cut : ∀ b ∈ B, mass A (dual A univ b) = 166) : False := by
  let W := U.biUnion (closedSet A)
  let R := univ \ (B ∪ W)
  have dis : Disjoint B W := by
    apply disjoint_left.mpr
    intro b m j
    obtain ⟨u,i,k⟩ := mem_biUnion.mp j
    rcases mem_insert.mp k with a|v
    · exact disjoint_left.mp sep i (a ▸ m)
    exact apart b m u i (mem_neighbors.mp v).2.symm
  have away (b) (m : b ∈ B) (v) (j : v ∈ W) : ¬ A.Adj b v := by
    obtain ⟨u,i,k⟩ := mem_biUnion.mp j
    rcases mem_insert.mp k with a|w
    · rw [a]
      exact apart b m _ i
    intro e
    obtain ⟨y,t,ne,no,two⟩ := (square_opposite h nb inside m).2
    have diff (z) (l : z ∈ B) : u ≠ z := fun eq => disjoint_left.mp sep i (eq.symm ▸ l)
    have := at_most_one h (cut b m) (db b m) (db y t) (du u i) no
      (apart b m u i) (apart y t u i) ne (diff b m) (diff y t)
      ⟨v,mem_label.mpr ⟨mem_univ _,e,(mem_neighbors.mp w).2⟩⟩
    omega
  have lower (b) (m : b ∈ B) : 4 ≤ (neighborsIn A R b).card :=
    square_exits h nb inside m (db b m) (away b m)
  have upper (v) (j : v ∈ R) : (neighborsIn A B v).card ≤ 1 :=
    four_exterior h nb (fun b m => (db b m).le) inside
      (fun m => (mem_sdiff.mp j).2 (mem_union_left _ m))
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [sum_const,smul_eq_mul,nb,← links,links_flip] at lo
  rw [sum_const,smul_eq_mul,mul_one,← links] at hi
  have size : R.card ≤ 15 := by
    have : 15 ≤ W.card := room h nu du
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis,nb]
    omega
  omega

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
