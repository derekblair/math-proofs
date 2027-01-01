import MathProofs.Erdos151.ProtectedCut

/-! Local bounds for surviving core vertices, independent of any extra edge floors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

section
variable {V : Type*} {G F A B : SimpleGraph V} {R I : Finset V} {x y : V} {k m t : ℕ}

def active (F : SimpleGraph V) (R : Finset V) := R.filter fun v => ∃ w, F.Adj v w

/-- Expose the witness before introducing a finite enumeration of V.
This keeps the decision procedure for the existential internal to active. -/
theorem mem_active : x ∈ active F R ↔ x ∈ R ∧ ∃ w, F.Adj x w :=
  mem_filter

theorem active_sub (F : SimpleGraph V) (R : Finset V) : active F R ⊆ R :=
  filter_subset _ _

theorem active_pos (a : ActiveIn F R) : 0 < (active F R).card := by
  obtain ⟨v,u,f⟩ := a
  exact card_pos.mpr ⟨v,mem_active.mpr ⟨u,f⟩⟩

theorem one_independent (A : SimpleGraph V) (x : V) : Independent A {x} := by
  intro u v i j e
  exact e.ne ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)

variable [Fintype V]

theorem outside_four (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (e : F.Adj x y) :
    ((neighborsIn G univ x) \ (neighborsIn F univ x)).card ≤ 4 := by
  have sub : neighborsIn F univ x ⊆ neighborsIn G univ x :=
    fun z i => mem_neighbors.mpr ⟨mem_univ z,core.1 (mem_neighbors.mp i).2⟩
  rw [card_sdiff_of_subset sub]
  have := core.degree_eight hk e
  have := bd x
  omega

theorem active_degree (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (e : F.Adj x y) (R : Finset V) :
    (neighborsIn G R x).card ≤ (neighborsIn F R x).card + 4 := by
  have sub : neighborsIn G R x ⊆ neighborsIn F R x ∪
      (neighborsIn G univ x \ neighborsIn F univ x) := by
    intro z u
    obtain ⟨r,g⟩ := mem_neighbors.mp u
    by_cases f : F.Adj x z
    · exact mem_union_left _ (mem_neighbors.mpr ⟨r,f⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,g⟩,
      fun i => f (mem_neighbors.mp i).2⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (outside_four core hk bd e) _))

theorem lone_four (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (e : F.Adj x y) (R : Finset V) : (R.filter (Lone G x)).card ≤ 4 := by
  have := core.lone_bound hk e (subset_univ R) (fun _ _ _ => mem_univ _)
  have := bd x
  omega

/-- Each active vertex saves at least k - 4 in the combined degree sum. -/
theorem budget (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (c : GoodOn G R A B) (bad : ¬ FreeIn G R (k + 1)) :
    mass (augment G A) R + mass (augment G B) R + (active F R).card * k ≤
      2 * (R.card * k) + (active F R).card * 4 := by
  have a := (c.augmented_thin bad).outside (active_sub F R)
  have b := (c.flip.augmented_thin bad).outside (active_sub F R)
  have point (v) (u : v ∈ active F R) :
      (neighborsIn (augment G A) R v).card + (neighborsIn (augment G B) R v).card ≤ k + 4 := by
    obtain ⟨r,w,f⟩ := mem_active.mp u
    rw [combined_degree c r]
    exact Nat.add_le_add (degree_cap hk bad v) (lone_four core hk bd f R)
  have p := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_add] at p
  omega

end

variable {V : Type*} {G F A B : SimpleGraph V} {R S J : Finset V} {x y z : V}

theorem link (coreSub : F ≤ G) (hk : G.CliqueFree 4) (R : Finset V) (x : V) :
    TriangleFreeOn G (neighborsIn F R x) := by
  have sub : neighborsIn F R x ⊆ neighborsIn G R x := fun _ u =>
    mem_neighbors.mpr ⟨(mem_neighbors.mp u).1,coreSub (mem_neighbors.mp u).2⟩
  exact fun _ _ _ a b c => (neighborhood_free G hk R x).1 (sub a) (sub b) (sub c)

theorem retained (s : J ⊆ neighborsIn F R x) (keep : J ⊆ S)
    (n : 0 < J.card) : ActiveIn F S := by
  obtain ⟨v,m⟩ := card_pos.mp n
  exact ⟨v,keep m,x,(mem_neighbors.mp (s m)).2.symm⟩

theorem lower_sum {k m : ℕ} (c : GoodOn G R A B) (bad : ¬ FreeIn G R (k+2))
    (ram : ∀ T : Finset V, RamseyOn T m (k+1)) (u : x ∈ R) :
    2 * R.card ≤ 2 * m + (neighborsIn G R x).card + (R.filter (Lone G x)).card := by
  have a := ((c.augmented_thin (k := k+1) bad).away u).excludes (ram _)
  have b := ((c.flip.augmented_thin (k := k+1) bad).away u).excludes (ram _)
  have := dual_size (G := augment G A) u
  have := dual_size (G := augment G B) u
  have := combined_degree c u
  omega

/-- Without an independent triple, a vertex in a link of size at least
five has at least two neighbors in that link. -/
theorem link_two (tf : TriangleFreeOn G J) (big : 5 ≤ J.card)
    (no : ¬ ∃ I ⊆ J, I.card = 3 ∧ Independent G I) (u : y ∈ J) :
    2 ≤ (neighborsIn G J y).card := by
  by_contra! small
  have := dual_size (G := G) u
  have sub : dual G J y ⊆ J := sdiff_subset
  obtain ⟨I,i,n,f⟩ := pair_of_three
    (G := G) (R := dual G J y) (fun _ _ _ a b c => tf (sub a) (sub b) (sub c)) (by omega)
  have out : y ∉ I := fun t => (mem_dual.mp (i t)).2.1 rfl
  exact no ⟨insert y I,insert_subset u (i.trans sub),by rw [card_insert_of_notMem out,n],
    f.insert_of fun _ t => (mem_dual.mp (i t)).2.2⟩

theorem lost_neighbors (coreSub : F ≤ G) (u : x ∈ R) (sub : S ⊆ R)
    (l : Legal G {x} S) (m : y ∈ S) (e : F.Adj x y) :
    (neighborsIn G S y).card + ((neighborsIn G (neighborsIn F R x) y).card + 1) ≤
      (neighborsIn G R y).card := by
  let P := neighborsIn G (neighborsIn F R x) y
  have out : x ∉ P := fun a => (mem_neighbors.mp (mem_neighbors.mp a).1).2.ne rfl
  have dis : Disjoint (neighborsIn G S y) (insert x P) := by
    apply disjoint_left.mpr
    intro v a b
    obtain ⟨s,g⟩ := mem_neighbors.mp a
    rcases mem_insert.mp b with rfl|p
    · exact disjoint_left.mp l.1 (mem_singleton_self _) s
    have f := (mem_neighbors.mp (mem_neighbors.mp p).1).2
    exact (l.2 x (mem_singleton_self _)).2
      (mem_neighbors.mpr ⟨mem_union_right _ m,coreSub e⟩)
      (mem_neighbors.mpr ⟨mem_union_right _ s,coreSub f⟩) g
  have inc : neighborsIn G S y ∪ insert x P ⊆ neighborsIn G R y := by
    apply union_subset (filter_subset_filter _ sub)
    apply insert_subset (mem_neighbors.mpr ⟨u,(coreSub e).symm⟩)
    intro v a
    exact mem_neighbors.mpr ⟨(mem_neighbors.mp (mem_neighbors.mp a).1).1,(mem_neighbors.mp a).2⟩
  have size := card_le_card inc
  rw [card_union_of_disjoint dis,card_insert_of_notMem out] at size
  exact size

end Erdos151.ActiveCuts
