import MathProofs.Erdos151.RamseyLiveTriangle

/-! Two nonadjacent active vertices suffice at 33 and 40 with the
sharper cutoffs and at 34 and 41 with the counting cutoffs.
A single active vertex suffices with one additional vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V}
  {x y : V} {k m : ℕ}

theorem quiet_degree (bad : ¬ FreeIn G R (k+2)) (ram : ∀ S : Finset V, RamseyOn S m (k+1))
    (u : x ∈ R) (p : Quiet G R x) : R.card ≤ m + (R.filter (Lone G x)).card := by
  obtain ⟨A,B,c,no⟩ := p.on_set
  have sub : neighborsIn (augment G A) R x ⊆ R.filter (Lone G x) := by
    intro w i
    obtain ⟨a,b⟩ := mem_neighbors.mp i
    exact mem_filter.mpr ⟨a,b.resolve_left (no w)⟩
  have := ((c.augmented_thin (k := k+1) bad).away u).excludes (ram _)
  have := dual_size (G := augment G A) u
  have := card_le_card sub
  omega

theorem small_live (hk : G.CliqueFree 4) (bad : ¬ FreeIn G R (k+2))
    (ram : ∀ S : Finset V, RamseyOn S m (k+1)) (n : m + 4 ≤ R.card) (cap : k+1 ≤ 9)
    (tf : TriangleFreeOn G (R.filter fun w => 8 ≤ (liveLink G R w).card)) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 := by
  let T := R.filter fun w => 8 ≤ (liveLink G R w).card
  intro w i
  by_contra! many
  have u : w ∈ T := mem_filter.mpr ⟨i,many⟩
  have p := quiet_exceptional hk u (filter_subset _ _) tf (by
    intro z j out
    by_contra! a
    exact out (mem_filter.mpr ⟨j,a⟩))
  have := quiet_degree bad ram i p
  have := live_size G R w
  have := degree_cap (k := k+1) hk bad w
  omega

variable {offset : ℕ}

theorem StarCutoffs.low_ten (cuts : StarCutoffs V offset)
    (hk : G.CliqueFree 4) (n : 40+offset ≤ R.card) (bad : ¬ FreeIn G R 10) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 := by
  have col : ColorableOn G R := Classical.byContradiction fun c =>
    bad (uncolored_pair hk (by decide : 8 ≤ 8) cuts.eight (by omega) c)
  exact small_live (k := 8) hk bad cuts.nine (by omega) (by decide)
    (cuts.exceptional_tf hk col bad n (filter_subset _ _) (fun _ i => (mem_filter.mp i).2))

set_option maxHeartbeats 800000 in
theorem StarCutoffs.low_nine (cuts : StarCutoffs V offset)
    (hk : G.CliqueFree 4) (n : 33+offset ≤ R.card) (bad : ¬ FreeIn G R 9) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 := by
  have col : ColorableOn G R := Classical.byContradiction fun c =>
    bad (uncolored_pair hk (by decide : 7 ≤ 8) cuts.seven (by omega) c)
  obtain ⟨A,B,c⟩ := col
  let T := R.filter fun w => 8 ≤ (liveLink G R w).card
  have s : T ⊆ R := filter_subset _ _
  have four {C D} (h : GoodOn G R C D) {v} (i : v ∈ T) :
      (neighborsIn (augment G C) R v).card ≤ 4 := by
    have := (mem_filter.mp i).2
    have := live_size G R v
    have := degree_cap (k := 8) hk bad v
    have := combined_degree h (s i)
    have := ((h.flip.augmented_thin (k := 8) bad).away (s i)).excludes (cuts.eight _)
    have := dual_size (G := augment G D) (s i)
    omega
  have meet {C D} (h : GoodOn G R C D) {v w} (i : v ∈ T) (j : w ∈ T) (ne : v ≠ w) :
      (augment G C).Adj v w := by
    by_contra no
    have a : w ∈ dual (augment G C) R v := mem_dual.mpr ⟨s j,ne.symm,no⟩
    have := (h.augmented_thin (k := 8) bad).second_bound (s i) a cuts.seven
    have := four h i
    have := four h j
    omega
  apply small_live (k := 7) hk bad cuts.eight (by omega) (by decide)
  intro v w z i j _ a b d
  have live : ¬ Lone G v w := fun f => f.2 ⟨z,b,d⟩
  exact c.disjoint (s i) (s j) ((meet c i j a.ne).resolve_right live)
    ((meet c.flip i j a.ne).resolve_right live)

theorem low41 (hk : G.CliqueFree 4) (n : 41 ≤ R.card) (bad : ¬ FreeIn G R 10) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 :=
  StarCutoffs.low_ten .counting hk n bad

theorem low34 (hk : G.CliqueFree 4) (n : 34 ≤ R.card) (bad : ¬ FreeIn G R 9) :
    ∀ w ∈ R, (liveLink G R w).card ≤ 7 :=
  StarCutoffs.low_nine .counting hk n bad

/-- After prescribing both centers the second deletion only costs
the two lone degrees, and can save their common lone neighbors. -/
theorem lone_pair_bound (hk : G.CliqueFree 4) (bad : ¬ FreeIn G R (k+3))
    (ram : ∀ S : Finset V, RamseyOn S m (k+1))
    (low : ∀ w ∈ R, (liveLink G R w).card ≤ 7)
    (i : x ∈ R) (j : y ∈ R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    R.card ≤ (R.filter (Lone G x)).card + (R.filter (Lone G y)).card + m + 1 := by
  obtain ⟨A,B,c,quiet⟩ := quiet_two hk i j no low
  have h : GoodOn G R A B :=
    ⟨c.red.trans inside_le,c.blue.trans inside_le,
      fun _ _ _ _ _ _ => c.redFree (mem_univ _) (mem_univ _) (mem_univ _),
      fun _ _ _ _ _ _ => c.blueFree (mem_univ _) (mem_univ _) (mem_univ _),
      fun _ _ a b e => c.cover (mem_univ _) (mem_univ _) ⟨e,a,b⟩,
      fun _ _ _ _ => c.disjoint (mem_univ _) (mem_univ _)⟩
  have small {w} (b : w ∈ ({x,y} : Finset V)) :
      (neighborsIn (augment G A) R w).card ≤ (R.filter (Lone G w)).card := by
    apply card_le_card
    intro r t
    obtain ⟨f,g⟩ := mem_neighbors.mp t
    exact mem_filter.mpr ⟨f,g.resolve_left (quiet w b r)⟩
  have away : y ∈ dual (augment G A) R x :=
    mem_dual.mpr ⟨j,ne.symm,fun e => no (augment_le h.red e)⟩
  have := (h.augmented_thin (k := k+2) bad).second_bound i away ram
  have := small (w := x) (mem_insert_self _ _)
  have := small (w := y) (by simp)
  omega

theorem double_transfer (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (ram : ∀ S : Finset V, RamseyOn S m (k+1)) (n : m+10 ≤ R.card)
    (low : ¬ FreeIn G R (k+3) → ∀ w ∈ R, (liveLink G R w).card ≤ 7) :
    FreeIn G R (k+3) := by
  by_contra bad
  have i := active_sub F R u
  have j := active_sub F R v
  obtain ⟨_,z,e⟩ := mem_active.mp u
  obtain ⟨_,w,f⟩ := mem_active.mp v
  have := lone_pair_bound (k := k) hk bad ram (low bad) i j ne no
  have := lone_four core hk bd e R
  have := lone_four core hk bd f R
  omega

theorem StarCutoffs.double_nine (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 33+offset ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 9 :=
  double_transfer (k := 6) core hk bd u v ne no cuts.seven (by omega) (cuts.low_nine hk n)

theorem StarCutoffs.double_ten (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 40+offset ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 10 :=
  double_transfer (k := 7) core hk bd u v ne no cuts.eight (by omega) (cuts.low_ten hk n)

theorem StarCutoffs.single_nine (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 34+offset ≤ R.card)
    (a : ActiveIn F R) : FreeIn G R 9 :=
  active_nine core hk bd cuts.eight (by omega) (by omega) a

theorem StarCutoffs.single_ten (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 41+offset ≤ R.card)
    (a : ActiveIn F R) : FreeIn G R 10 :=
  active_ten core hk bd cuts.nine cuts.eight (by omega) (by omega) (by omega) a

theorem double34 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 34 ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 9 :=
  StarCutoffs.double_nine .counting core hk bd n u v ne no

theorem double41 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) (n : 41 ≤ R.card)
    (u : x ∈ active F R) (v : y ∈ active F R) (ne : x ≠ y) (no : ¬ G.Adj x y) :
    FreeIn G R 10 :=
  StarCutoffs.double_ten .counting core hk bd n u v ne no

theorem single41 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (nine : ∀ S : Finset V, RamseyOn S 36 9) (n : 41 ≤ R.card)
    (a : ActiveIn F R) : FreeIn G R 10 := by
  obtain ⟨v,i,w,e⟩ := a
  by_contra bad
  have p := quiet_exceptional (Z := {v}) hk (mem_singleton_self _)
    (singleton_subset_iff.mpr i) (by
      intro x y z h j _ f
      exact (f.ne ((mem_singleton.mp h).trans (mem_singleton.mp j).symm)).elim)
    (fun z m _ => low41 hk n bad z m)
  have := quiet_degree (k := 8) bad nine i p
  have := lone_four core hk bd e R
  omega

end Erdos151.ActiveCuts
