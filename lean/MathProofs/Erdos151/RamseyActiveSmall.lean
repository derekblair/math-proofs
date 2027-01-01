import MathProofs.Erdos151.RamseyActiveBasic

/-! The first two steps with an active vertex use the ordinary 18- and
24-vertex Ramsey bounds. No classification of small graphs is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F A B : SimpleGraph V} {R : Finset V} {x y : V} {k m : ℕ}

theorem trim_active (live : ActiveIn F R) (pos : 0 < m) (enough : m ≤ R.card)
    (step : ∀ S ⊆ R, S.card = m → ActiveIn F S → FreeIn G S k) : FreeIn G R k := by
  obtain ⟨v,u,w,e⟩ := live
  obtain ⟨S,i,s,n⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr u)
    (by rw [card_singleton]; omega : ({v} : Finset V).card ≤ m) enough
  exact (step S s n ⟨v,singleton_subset_iff.mp i,w,e⟩).mono s

variable [Fintype V]

theorem small_uncolored (hk : G.CliqueFree 4) (c : ¬ ColorableOn G R)
    (small : k ≤ 8) : FreeIn G R k := by
  obtain ⟨Q,h,supp⟩ := core_on c
  obtain ⟨a,b,e⟩ := h.edge
  have sub : neighborsIn Q univ a ⊆ neighborsIn G R a :=
    fun _ u => mem_neighbors.mpr
      ⟨supp (mem_neighbors.mp u).2.symm,h.1 (mem_neighbors.mp u).2⟩
  exact ⟨_,filter_subset _ _,small.trans ((h.degree_eight hk e).trans (card_le_card sub)),
    neighborhood_free G hk R a⟩

/-- When the augmented degrees are both at least five, each color
must occur on an edge between the surviving nonlone neighbors. -/
theorem link_color (c : GoodOn G R A B) (n : R.card = 23) (u : x ∈ R)
    (low : (neighborsIn G R x).card ≤ 6) (few : (R.filter (Lone G x)).card ≤ 4)
    (bad : ¬ FreeIn G R 7) :
    ∃ a ∈ liveLink G R x, ∃ b ∈ liveLink G R x, B.Adj a b := by
  by_contra! none
  have := dual_size (G := G) u
  obtain ⟨v,p⟩ := card_pos.mp (show 0 < (dual G R x).card by omega)
  obtain ⟨_,ne,no⟩ := mem_dual.mp p
  have rest : Independent B (liveLink G R x \ ∅) := by
    rw [sdiff_empty]
    exact fun _ _ i j => none _ i _ j
  obtain ⟨C,D,h,d,_⟩ := c.repaint (K := ∅) (by simp [Independent]) rest ne
    (fun e => no e.symm)
  have := ((h.augmented_thin (k := 6) bad).away u).excludes (ramsey_six _)
  have := dual_size (G := augment G C) u
  rw [card_empty] at d
  omega

theorem free23 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 23) (live : ActiveIn F R) : FreeIn G R 7 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    obtain ⟨v,u,w,e⟩ := live
    by_contra bad
    have low := degree_cap (k := 6) hk bad v
    have few := lone_four core hk bd e R
    have := lower_sum (k := 5) c bad ramsey_six u
    have := live_size G R v
    obtain ⟨a,i,b,j,f⟩ := link_color c.flip n u low few bad
    obtain ⟨p,hp,q,hq,g⟩ := link_color c n u low few bad
    have pair : liveLink G R v = {a,b} := (eq_of_subset_of_card_le
      (show ({a,b} : Finset V) ⊆ liveLink G R v by
        simp [insert_subset_iff,singleton_subset_iff,i,j])
      (by rw [card_pair_eq_two_iff.mpr f.ne]; omega)).symm
    have sub : liveLink G R v ⊆ R := sdiff_subset.trans (filter_subset _ _)
    have opp := c.disjoint (sub i) (sub j) f
    simp only [pair,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | exact g.ne rfl | exact opp g | exact opp g.symm
  exact small_uncolored hk col (by decide)

/-- If the cost permits retaining one or two core neighbors, the
smaller residual is still active. -/
theorem descend (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (u : x ∈ R) (e : F.Adj x y) (room : 2 ≤ m) (_gap : m + 5 ≤ R.card)
    (lo : 5 ≤ (neighborsIn G R x).card)
    (hi : m + (neighborsIn G R x).card ≤ R.card + 1)
    (tight : m + 6 ≤ R.card ∨ m + (neighborsIn G R x).card ≤ R.card)
    (step : ∀ S ⊆ R, S.card = m → ActiveIn F S → FreeIn G S k) :
    FreeIn G R (k + 1) := by
  have := active_degree core hk bd e R
  have choose : ∃ I ⊆ neighborsIn F R x, Independent G I ∧ 0 < I.card ∧ I.card ≤ m ∧
      m + (neighborsIn G R x).card + 1 ≤ R.card + I.card := by
    by_cases small : m + (neighborsIn G R x).card ≤ R.card
    · obtain ⟨v,a⟩ := card_pos.mp (show 0 < (neighborsIn F R x).card by omega)
      exact ⟨{v},singleton_subset_iff.mpr a,one_independent _ _,by simp,
        by rw [card_singleton]; omega,by rw [card_singleton]; omega⟩
    obtain ⟨J,j,t,i⟩ := pair_of_three (link core.1 hk R x) (by omega)
    exact ⟨J,j,i,by omega,by omega,by omega⟩
  obtain ⟨I,i,f,pos,small,cost⟩ := choose
  obtain ⟨S,s,keep,size,l⟩ := anchor_residual core u i f small cost
  exact free_anchor u s l (step S s size (retained i keep pos))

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
  have sub : dual G R x ⊆ R := sdiff_subset
  have enough : m ≤ (dual G R x).card := by omega
  exact free_anchor u sub legal (trim_active other (by omega : 0 < m) enough
    fun T i => step T (i.trans sub))

theorem free29 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 29) (live : ActiveIn F R) : FreeIn G R 8 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    obtain ⟨v,u,w,e⟩ := live
    by_contra bad
    have := lower_sum (k := 6) c bad ramsey_seven u
    have := lone_four core hk bd e R
    have := degree_cap (k := 7) hk bad v
    exact bad (descend (k := 7) (m := 23) core hk bd u e (by decide) (by omega) (by omega)
      (by omega) (by omega) fun _ _ size a => free23 core hk bd size a)
  exact small_uncolored hk col (by decide)

end Erdos151.ActiveCuts
