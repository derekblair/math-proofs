import MathProofs.Erdos151.RamseyActiveSmall

/-! In a failed transfer every surviving core edge has a prescribed
number of common neighbors. Count common neighbors in the host first,
then show that all those edges must belong to the core. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {R S J : Finset V} {x y z : V} {k m t : ℕ}

theorem lost_common (u : x ∈ R) (s : S ⊆ R) (l : Legal G {x} S)
    (a : y ∈ S) (e : G.Adj x y) :
    (neighborsIn G S y).card + (neighborsIn G (neighborsIn G R x) y).card + 1 ≤
      (neighborsIn G R y).card := by
  let C := neighborsIn G (neighborsIn G R x) y
  have out : x ∉ C := fun p => (mem_neighbors.mp (mem_neighbors.mp p).1).2.ne rfl
  have dis : Disjoint (neighborsIn G S y) (insert x C) := by
    apply disjoint_left.mpr
    intro v i j
    obtain ⟨b,g⟩ := mem_neighbors.mp i
    rcases mem_insert.mp j with rfl|p
    · exact disjoint_left.mp l.1 (mem_singleton_self _) b
    exact (l.2 x (mem_singleton_self _)).2
      (mem_neighbors.mpr ⟨mem_union_right _ a,e⟩)
      (mem_neighbors.mpr ⟨mem_union_right _ b,(mem_neighbors.mp (mem_neighbors.mp p).1).2⟩) g
  have inc : neighborsIn G S y ∪ insert x C ⊆ neighborsIn G R y :=
    union_subset (filter_subset_filter _ s) (insert_subset (mem_neighbors.mpr ⟨u,e.symm⟩)
      (filter_subset_filter _ (filter_subset _ _)))
  have size := card_le_card inc
  rw [card_union_of_disjoint dis,card_insert_of_notMem out,← Nat.add_assoc] at size
  exact size

theorem off_pair (tf : TriangleFreeOn G J) (u : y ∈ J) (many : 4 ≤ J.card)
    (no : ¬ ∃ I ⊆ J, I.card = 3 ∧ Independent G I) :
    1 ≤ (dual G J y).card ∧ (dual G J y).card ≤ 2 := by
  have := dual_size (G := G) u
  have small : Thin G J 2 := by
    refine ⟨tf,?_⟩
    intro I i f
    by_contra! big
    obtain ⟨T,s,n⟩ := exists_subset_card_eq (show 3 ≤ I.card by omega)
    exact no ⟨T,s.trans i,n,f.subset s⟩
  have := small.deg u
  refine ⟨by omega,?_⟩
  by_contra! big
  obtain ⟨I,i,n,f⟩ := pair_of_three (small.away u).tf (by omega)
  have := (small.away u).cap I i f
  omega

variable [Fintype V]

/-- Below degree five there may be no surviving core neighbor to keep.
A second active vertex missing the first one suffices in this case. -/
theorem descend_pair (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (u : x ∈ R) (e : F.Adj x y) (other : ActiveIn F (dual G R x))
    (room : 2 ≤ m) (gap : m + 5 ≤ R.card)
    (hi : m + (neighborsIn G R x).card ≤ R.card + 1)
    (tight : m + 6 ≤ R.card ∨ m + (neighborsIn G R x).card ≤ R.card)
    (step : ∀ T ⊆ R, T.card = m → ActiveIn F T → FreeIn G T k) :
    FreeIn G R (k + 1) := by
  by_cases lo : 5 ≤ (neighborsIn G R x).card
  · exact descend core hk bd u e room gap lo hi tight step
  have := dual_size (G := G) u
  have legal : Legal G {x} (dual G R x) := by
    refine ⟨disjoint_singleton_left.mpr (fun a => (mem_dual.mp a).2.1 rfl),?_⟩
    intro v a
    rw [mem_singleton] at a
    subst v
    have none (w) (i : w ∈ {x} ∪ dual G R x) : ¬ G.Adj x w := by
      rcases mem_union.mp i with h|h
      · exact fun g => g.ne (mem_singleton.mp h).symm
      exact (mem_dual.mp h).2.2
    exact ⟨fun w i l => none w i l.1,fun _ _ i _ _ =>
      none _ (mem_neighbors.mp i).1 (mem_neighbors.mp i).2⟩
  exact free_anchor u sdiff_subset legal (trim_active (m := m) other (by omega) (by omega)
    fun T i => step T (i.trans sdiff_subset))

/-- Both successive single-anchor steps have failed. -/
structure Rigid (G F : SimpleGraph V) (R : Finset V) (d : ℕ) : Prop where
  degree : ∀ x ∈ active F R, (neighborsIn F R x).card = d
  common : ∀ ⦃x y⦄, x ∈ R → y ∈ R → F.Adj x y →
    (neighborsIn G (neighborsIn G R x) y).card = d - 3
  closed : ∀ ⦃x y z⦄, x ∈ R → y ∈ R → z ∈ R → F.Adj x y →
    G.Adj x z → G.Adj y z → F.Adj x z

/-- For (k,m,t) equal to (7,29,23) or (8,35,29), failure forces
core degree k-3 and host codegree k-6 throughout the active part. -/
theorem rigid_of_failure (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (bad : ¬ FreeIn G R (k + 2)) (base : 7 ≤ k) (size : R.card + 1 = m + k)
    (next : t + 6 = m) (room : 2 ≤ t)
    (lower : ∀ x ∈ active F R, 5 ≤ (neighborsIn G R x).card)
    (first : ∀ S ⊆ R, S.card = m → ActiveIn F S → FreeIn G S (k+1))
    (second : ∀ S ⊆ R, S.card = t → ActiveIn F S → FreeIn G S k) :
    Rigid G F R (k-3) := by
  have cap := degree_cap (k := k+1) hk bad
  have minF (v) (a : v ∈ active F R) : k-3 ≤ (neighborsIn F R v).card := by
    obtain ⟨u,w,e⟩ := mem_filter.mp a
    have := active_degree core hk bd e R
    by_contra! small
    exact bad (descend (m := m) (k := k+1) core hk bd u e (by omega) (by omega) (lower v a)
      (by omega) (by omega) first)
  have off {v w} (a : v ∈ active F R) (b : w ∈ neighborsIn F R v) :
      1 ≤ (dual G (neighborsIn F R v) w).card ∧
      (dual G (neighborsIn F R v) w).card ≤ 2 := by
    have := minF v a
    apply off_pair (link core.1 hk R v) b (by omega)
    rintro ⟨J,j,n,i⟩
    have := cap v
    obtain ⟨S,s,keep,sz,l⟩ := anchor_residual (m := m) core (active_sub F R a) j i
      (by omega) (by omega)
    exact bad (free_anchor (active_sub F R a) s l (first S s sz (retained j keep (by omega))))
  have bound {v w} (u : v ∈ R) (a : w ∈ R) (e : F.Adj v w) :
      (neighborsIn G (neighborsIn G R v) w).card ≤ k-6 := by
    by_contra! high
    have act : v ∈ active F R := mem_filter.mpr ⟨u,w,e⟩
    have b : w ∈ neighborsIn F R v := mem_neighbors.mpr ⟨a,e⟩
    obtain ⟨z,p⟩ := card_pos.mp (off act b).1
    obtain ⟨j,ne,no⟩ := mem_dual.mp p
    have sub : ({w,z} : Finset V) ⊆ neighborsIn F R v :=
      insert_subset b (singleton_subset_iff.mpr j)
    have ind : Independent G {w,z} :=
      (one_independent G z).insert_of fun r h => (mem_singleton.mp h).symm ▸ no
    have := cap v
    obtain ⟨S,s,keep,sz,l⟩ := anchor_residual (m := m-1) core u sub ind
      (by rw [card_pair_eq_two_iff.mpr ne.symm]; omega)
      (by rw [card_pair_eq_two_iff.mpr ne.symm]; omega)
    have wS := keep (mem_insert_self _ _)
    have zS : z ∈ S := keep (by simp)
    have other : ActiveIn F (dual G S w) :=
      ⟨z,mem_dual.mpr ⟨zS,ne,no⟩,v,(mem_neighbors.mp j).2.symm⟩
    have := lost_common u s l wS (core.1 e)
    have := cap w
    exact bad (free_anchor u s l (descend_pair (m := t) (k := k) core hk bd wS e.symm other room
      (by omega) (by omega) (by omega) fun T i => second T (i.trans s)))
  have eqs {v w} (u : v ∈ R) (a : w ∈ R) (e : F.Adj v w) :
      (neighborsIn F R v).card = k-3 ∧
      (neighborsIn G (neighborsIn G R v) w).card = k-3-3 ∧
      neighborsIn G (neighborsIn G R v) w = neighborsIn G (neighborsIn F R v) w := by
    have act : v ∈ active F R := mem_filter.mpr ⟨u,w,e⟩
    have b : w ∈ neighborsIn F R v := mem_neighbors.mpr ⟨a,e⟩
    have inc : neighborsIn G (neighborsIn F R v) w ⊆ neighborsIn G (neighborsIn G R v) w :=
      filter_subset_filter _ (fun _ i =>
        mem_neighbors.mpr ⟨(mem_neighbors.mp i).1,core.1 (mem_neighbors.mp i).2⟩)
    have := minF v act
    have := (off act b).2
    have := dual_size (G := G) b
    have := bound u a e
    have := card_le_card inc
    exact ⟨by omega,by omega,(eq_of_subset_of_card_le inc (by omega)).symm⟩
  refine ⟨?_,fun _ _ u a e => (eqs u a e).2.1,?_⟩
  · intro v a
    obtain ⟨w,b⟩ := card_pos.mp (show 0 < (neighborsIn F R v).card by
      have := minF v a
      omega)
    exact (eqs (active_sub F R a) (mem_neighbors.mp b).1 (mem_neighbors.mp b).2).1
  · intro v w r u a h e f g
    have i : r ∈ neighborsIn G (neighborsIn G R v) w :=
      mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨h,f⟩,g⟩
    rw [(eqs u a e).2.2] at i
    exact (mem_neighbors.mp (mem_neighbors.mp i).1).2

end Erdos151.ActiveCuts
