import MathProofs.Erdos151.RamseyRepeatEdge

/-! Doubles shared with opposite ends of a triple edge would
put four marks outside the third triple. Orient the only edge
so that repeats can occur at its first endpoint only. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ThreeCharges
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}
  {a b c : Point}

theorem orient (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ac : A.Adj a c) :
    Disjoint (neighborsIn A D b) (neighborsIn A D c) ∨
    Disjoint (neighborsIn A D b) (neighborsIn A D a) := by
  by_contra fail
  have both := not_or.mp fail
  obtain ⟨d,u,v⟩ := not_disjoint_iff.mp both.1
  obtain ⟨f,r,s⟩ := not_disjoint_iff.mp both.2
  have sep := opposite_doubles p.rows (mem_triple.mpr (p.triple a i))
    (mem_triple.mpr (p.triple c k)) ac (mem_neighbors.mp s).2 (mem_neighbors.mp v).2
  have bound := card_le_card (union_subset (near_triple p.rows (mem_neighbors.mp r).2)
    (near_triple p.rows (mem_neighbors.mp u).2))
  rw [card_union_of_disjoint sep,p.pair f (mem_neighbors.mp r).1,
    p.pair d (mem_neighbors.mp u).1,other_three (p.triple b j)] at bound
  omega

theorem impossible (p : ThreeCharges A L T D) : False := by
  obtain ⟨a,i,c,k,ac⟩ := p.has_edge
  have less : ({a,c} : Finset Point).card < T.card := by
    rw [card_pair_eq_two_iff.mpr ac.ne,p.three]
    omega
  obtain ⟨b,j,out⟩ := exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at out
  have zero : neighborsIn A T b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y m
    obtain ⟨u,e⟩ := mem_neighbors.mp m
    have ay : y ≠ a := by
      rintro rfl
      exact p.no_path k j i out.2.symm ac.symm e
    have cy : y ≠ c := by
      rintro rfl
      exact p.no_path i j k out.1.symm ac e
    have inc : insert y (insert b ({a,c} : Finset Point)) ⊆ T :=
      insert_subset u (insert_subset j (insert_subset i (singleton_subset_iff.mpr k)))
    have count := card_le_card inc
    have absent : y ∉ insert b ({a,c} : Finset Point) := by simp [e.ne.symm,ay,cy]
    have diff : b ∉ ({a,c} : Finset Point) := by simp [out.1,out.2]
    rw [card_insert_of_notMem absent,card_insert_of_notMem diff,
      card_pair_eq_two_iff.mpr ac.ne,p.three] at count
    omega
  have left := LowPairs.mass_bound p.rows.thin.tf (T.erase b)
  rw [card_erase_of_mem j,p.three] at left
  have cut := mass_erase A j
  rw [zero,card_empty] at cut
  have few : mass A T ≤ 2 := by omega
  rcases p.orient i j k ac with side|side
  · exact p.one_edge i j k out.1.symm out.2 ac few side
  exact p.one_edge k j i out.2.symm out.1 ac.symm few side

end Erdos151.MarkSums.ThreeCharges
