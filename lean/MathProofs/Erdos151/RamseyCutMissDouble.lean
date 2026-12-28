import MathProofs.Erdos151.RamseyCutDoubleSquare

/-! The other four triples miss the paying vertex by the cut
at a tight leaf. This produces the forbidden pair of squares. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z a d : Point}

set_option maxHeartbeats 1200000 in
theorem CutDouble.separate (q : CutDouble A L x) (c : Center A L a)
    (size : (block L (L a)).card = 3)
    (j : y ∈ triples L) (k : z ∈ triples L) (ne : y ≠ z) (ay : A.Adj a y) (az : A.Adj a z)
    (l : (neighborsIn A (triples L) y).card = 1)
    (r : (neighborsIn A (triples L) z).card = 1)
    (pay : 0 < spare A L d) (yd : A.Adj y d) (zd : A.Adj z d)
    (tight : (∑ w ∈ neighborsIn A univ y, spare A L w) = 2) : False := by
  have p := q.data
  obtain ⟨cut,spend⟩ := q.payer c.mem j k ne ay az l pay yd zd tight
  have outside : d ∉ triples L := by
    intro t
    rw [p.no_spare q.two.ge q.miss t] at pay
    omega
  have dd : (neighborsIn A univ d).card = 6 := by
    rw [spare,if_neg outside] at spend
    omega
  let S : Finset Point := {a,y,z}
  let U := insert d S
  let B := triples L \ S
  have sub : S ⊆ triples L := insert_subset c.mem (insert_subset j (singleton_subset_iff.mpr k))
  have ds : d ∉ S := fun t => outside (sub t)
  have ad : a ≠ d := fun e => outside (e ▸ c.mem)
  have n : S.card = 3 := by
    have out : a ∉ ({y,z} : Finset Point) := by simp [ay.ne,az.ne]
    unfold S
    rw [card_insert_of_notMem out,card_pair_eq_two_iff.mpr ne]
  have nu : U.card = 4 := by unfold U; rw [card_insert_of_notMem ds,n]
  have nb : B.card = 4 := by unfold B; rw [card_sdiff_of_subset sub,p.size,n]
  have sep : Disjoint U B := by
    apply disjoint_left.mpr
    intro u m t
    obtain ⟨i,out⟩ := mem_sdiff.mp t
    exact out ((mem_insert.mp m).resolve_left (fun e => outside (e ▸ i)))
  have du (u) (m : u ∈ U) : (neighborsIn A univ u).card = 6 := by
    rcases mem_insert.mp m with rfl|t
    · exact dd
    exact q.six (sub t)
  have mu : d ∈ U := mem_insert_self _ _
  have ma : a ∈ U := by simp [U,S]
  have my : y ∈ U := by simp [U,S]
  have mz : z ∈ U := by simp [U,S]
  have iu (u) (m : u ∈ U) : 2 ≤ (neighborsIn A U u).card := by
    simp only [U,S,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact one_lt_card.mpr ⟨y,mem_neighbors.mpr ⟨my,yd.symm⟩,z,mem_neighbors.mpr ⟨mz,zd.symm⟩,ne⟩
    · exact one_lt_card.mpr ⟨y,mem_neighbors.mpr ⟨my,ay⟩,z,mem_neighbors.mpr ⟨mz,az⟩,ne⟩
    · exact one_lt_card.mpr ⟨a,mem_neighbors.mpr ⟨ma,ay.symm⟩,d,mem_neighbors.mpr ⟨mu,yd⟩,ad⟩
    exact one_lt_card.mpr ⟨a,mem_neighbors.mpr ⟨ma,az.symm⟩,d,mem_neighbors.mpr ⟨mu,zd⟩,ad⟩
  have cover : triples L ⊆ U ∪ B := by
    intro v m
    by_cases t : v ∈ S
    · exact mem_union_left _ (mem_insert_of_mem t)
    exact mem_union_right _ (mem_sdiff.mpr ⟨m,t⟩)
  refine q.square spend mu sep nu nb du iu (fun _ t => (mem_sdiff.mp t).1) cover ?_
  have pair : neighborsIn A (triples L) a = {y,z} := by
    have := block_degree p.rows c.mem
    exact (eq_of_subset_of_card_le (insert_subset (mem_neighbors.mpr ⟨j,ay⟩)
      (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨k,az⟩)))
      (by rw [card_pair_eq_two_iff.mpr ne]; omega)).symm
  intro u m b t
  have i := (mem_sdiff.mp t).1
  have out := (mem_sdiff.mp t).2
  simp only [S,mem_insert,mem_singleton,not_or] at out
  have by' : ¬ A.Adj y b := fun e => out.1 (card_le_one_iff.mp l.le
    (mem_neighbors.mpr ⟨i,e⟩) (mem_neighbors.mpr ⟨c.mem,ay.symm⟩))
  have bz : ¬ A.Adj z b := fun e => out.1 (card_le_one_iff.mp r.le
    (mem_neighbors.mpr ⟨i,e⟩) (mem_neighbors.mpr ⟨c.mem,az.symm⟩))
  simp only [U,S,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl
  · intro e
    have cap := CutMissTriple.at_most_one p.rows.thin cut (q.six j) (q.six k) (q.six i)
      (p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) ay az)
      by' bz ne.symm out.2.1 out.2.2 ⟨d,mem_label.mpr ⟨mem_univ _,yd,e.symm⟩⟩
    exact ad (card_le_one_iff.mp cap (mem_label.mpr ⟨mem_univ _,ay.symm,az.symm⟩)
      (mem_label.mpr ⟨mem_univ _,yd,zd⟩))
  · intro e
    have h : b ∈ neighborsIn A (triples L) a := mem_neighbors.mpr ⟨i,e⟩
    rw [pair,mem_insert,mem_singleton] at h
    exact h.elim out.2.1 out.2.2
  · exact by'
  exact bz

theorem Seven127.no_cut_missed_double (p : Seven127 A L) (many : 2 ≤ (twice L).card)
    (floor : 40 ≤ ∑ z, (L z).card) (two : (L x).card = 2)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : False := by
  have q : CutDouble A L x := ⟨p,two,miss⟩
  obtain ⟨a,c,size⟩ := q.center many floor
  obtain ⟨y,j,z,k,ne,ay,az,l,r⟩ := c.cut_leaves p.rows size
  obtain ⟨d,pay,yd,zd,hit⟩ := q.shared c.mem j k ne ay az l r
  rcases hit with h|h
  · exact q.separate c size j k ne ay az l r pay yd zd h
  exact q.separate c size k j ne.symm az ay r l pay zd yd h

end Erdos151.MarkSums.TripleBlocks
