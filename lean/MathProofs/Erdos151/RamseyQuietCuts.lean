import MathProofs.Erdos151.RamseyQuiet
import MathProofs.Erdos151.RamseyActiveSmall

/-! Five forced incidences in each augmented color suffice for the
two active transfers. At degree cap nine only the vertices with eight
nonlone edges need a second deletion. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F A B : SimpleGraph V} {R : Finset V}
  {x y : V} {k m t : ℕ}

theorem five (h : Thin A R (k+2)) (ram : ∀ S : Finset V, RamseyOn S m (k+2))
    (n : m + 5 ≤ R.card) (u : x ∈ R) : 5 ≤ (neighborsIn A R x).card := by
  have := (h.away u).excludes (ram _)
  have := dual_size (G := A) u
  omega

theorem low_meet (h : Thin A R (k+2)) (ram : ∀ S : Finset V, RamseyOn S t (k+1))
    (n : t + 12 ≤ R.card) (u : x ∈ R) (v : y ∈ R) (ne : x ≠ y)
    (a : (neighborsIn A R x).card ≤ 5) (b : (neighborsIn A R y).card ≤ 5) :
    A.Adj x y := by
  by_contra no
  have i : y ∈ dual A R x := mem_dual.mpr ⟨v,ne.symm,no⟩
  have := h.second_bound u i ram
  omega

variable [Fintype V]

/-- Start at any vertex with eight or more nonlone edges if one exists.
Otherwise every vertex can be chosen as the center. -/
theorem quiet_transfer (hk : G.CliqueFree 4) (col : ColorableOn G R)
    (u : x ∈ R) (few : (R.filter (Lone G x)).card ≤ 4)
    (cap : k + 2 ≤ 9) (ram : ∀ S : Finset V, RamseyOn S m (k+2))
    (n : m + 5 ≤ R.card) (prev : ∀ S : Finset V, RamseyOn S t (k+1))
    (gap : k + 2 ≤ 8 ∨ t + 12 ≤ R.card) : FreeIn G R (k+3) := by
  by_contra bad
  have rule {v : V} (i : v ∈ R) (f : (R.filter (Lone G v)).card ≤ 4)
      (p : Quiet G R v) : False := by
    obtain ⟨C,D,h,none⟩ := p.on_set
    have lo := five (k := k) (h.augmented_thin (k := k+2) bad) ram n i
    have sub : neighborsIn (augment G C) R v ⊆ R.filter (Lone G v) := by
      intro w j
      obtain ⟨a,b⟩ := mem_neighbors.mp j
      exact mem_filter.mpr ⟨a,b.resolve_left (none w)⟩
    exact (not_le.mpr lo) ((card_le_card sub).trans f)
  let T := R.filter fun v => 8 ≤ (liveLink G R v).card
  by_cases any : T.Nonempty
  · obtain ⟨v,i⟩ := any
    obtain ⟨A,B,c⟩ := col
    have a := c.augmented_thin (k := k+2) bad
    have b := c.flip.augmented_thin (k := k+2) bad
    have sub : T ⊆ R := filter_subset _ _
    have tight (w) (j : w ∈ T) :
        (neighborsIn (augment G A) R w).card ≤ 5 ∧
        (neighborsIn (augment G B) R w).card ≤ 5 ∧ (R.filter (Lone G w)).card ≤ 1 ∧
        t + 12 ≤ R.card := by
      obtain ⟨r,high⟩ := mem_filter.mp j
      have := five (k := k) a ram n r
      have := five (k := k) b ram n r
      have := degree_cap (k := k+2) hk bad w
      have := live_size G R w
      have := combined_degree c r
      omega
    have sep : ∀ ⦃z w⦄, z ∈ T → w ∈ T → G.Adj z w → Lone G z w := by
      intro z w j l e
      obtain ⟨az,bz,_,sz⟩ := tight z j
      obtain ⟨aw,bw,_,_⟩ := tight w l
      have red := low_meet (k := k) a prev sz (sub j) (sub l) e.ne az aw
      have blue := low_meet (k := k) b prev sz (sub j) (sub l) e.ne bz bw
      by_contra no
      exact c.disjoint (sub j) (sub l) (red.resolve_right no) (blue.resolve_right no)
    apply rule (sub i) ((tight v i).2.2.1.trans (by decide))
    apply quiet_color hk i sub sep
    intro w r out
    have : ¬ 8 ≤ (liveLink G R w).card := fun h => out (mem_filter.mpr ⟨r,h⟩)
    omega
  apply rule u few
  apply quiet_color (T := {x}) hk (mem_singleton_self _) (singleton_subset_iff.mpr u)
  · intro v w a b e
    exact (e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)).elim
  intro w r _
  have : ¬ 8 ≤ (liveLink G R w).card := fun h => any ⟨w,mem_filter.mpr ⟨r,h⟩⟩
  omega

theorem uncolored34 (hk : G.CliqueFree 4) (n : 34 ≤ R.card)
    (c : ¬ ColorableOn G R) : FreeIn G R 9 := by
  by_contra bad
  obtain ⟨Q,h,supp⟩ := core_on c
  obtain ⟨v,w,e,thick⟩ := h.thick
  have big := thick.trans (card_le_card (common_subset h supp v w))
  have := degree_cap (k := 8) hk bad v
  have := degree_cap (k := 8) hk bad w
  obtain ⟨S,s,l,size,_⟩ := two_anchors h hk supp e
  apply bad
  apply free_two (supp e) (supp e.symm) e.ne s l
  by_cases col : ColorableOn G S
  · exact colored_free (ramsey_seven S) (by omega) col
  exact small_uncolored hk col (by decide)

theorem active_nine (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (ram : ∀ S : Finset V, RamseyOn S m 8) (n : 34 ≤ R.card) (room : m+5 ≤ R.card)
    (live : ActiveIn F R) : FreeIn G R 9 := by
  by_cases col : ColorableOn G R
  · obtain ⟨v,u,w,e⟩ := live
    exact quiet_transfer (k := 6) hk col u (lone_four core hk bd e R)
      (by decide) ram room ramsey_seven (.inl (by decide))
  exact uncolored34 hk n col

theorem active_ten (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (ram : ∀ S : Finset V, RamseyOn S m 9) (prev : ∀ S : Finset V, RamseyOn S t 8)
    (n : 41 ≤ R.card) (room : m+5 ≤ R.card) (gap : t+12 ≤ R.card)
    (live : ActiveIn F R) : FreeIn G R 10 := by
  by_cases col : ColorableOn G R
  · obtain ⟨v,u,w,e⟩ := live
    exact quiet_transfer (k := 7) hk col u (lone_four core hk bd e R)
      (by decide) ram room prev (.inr gap)
  exact ten_of_uncolored hk n col

end Erdos151.ActiveCuts
