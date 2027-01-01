import MathProofs.Erdos151.ColorSwitch
import MathProofs.Erdos151.Transfer

/-! Transfers using protected vertices in the two kinds of cuts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G F A B : SimpleGraph V} {S R T : Finset V} {v w x y : V}

def ProtectedAt (G : SimpleGraph V) (R : Finset V) (w : V) : Prop :=
  w ∈ R ∧ (neighborsIn G R w).card ≤ 9 ∧ (R.filter (Lone G w)).card ≤ 4

theorem GoodOn.augmented_thin {k : ℕ} (c : GoodOn G R A B) (bad : ¬ FreeIn G R (k + 1)) :
    Thin (augment G A) R k := by
  refine ⟨augmented_triangleFree c.red c.redFree,?_⟩
  intro I s i
  by_contra! many
  exact bad ⟨I,s,many,free_of_independent c s i⟩

variable [Fintype V]

theorem core_protected {P : Finset V} (h : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (l : Legal G P R) (m : v ∈ P) (i : w ∈ R) (e : F.Adj v w) : ProtectedAt G R w := by
  have := h.lone_bound hk e.symm (subset_univ R) (fun _ _ _ => mem_univ _)
  have := bd w
  exact ⟨i,protected_degree h bd m l i e,by omega⟩

variable {r : ℕ}

theorem protected_ten (hk : G.CliqueFree 4) (lo : DegreeBound V r 7)
    (base : 41 ≤ r) (n : r ≤ R.card)
    (p : ProtectedAt G R v) : FreeIn G R 10 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    obtain ⟨m,d,f⟩ := p
    have ra := lo (c.augmented_thin (k := 9) bad) n m
    have rb := lo (c.flip.augmented_thin (k := 9) bad) n m
    have := combined_degree c m
    omega
  · exact ten_of_uncolored hk (by omega) col

omit [Fintype V] in
theorem Thin.opposite {k : ℕ} (h : Thin G R 10) (lo : DegreeBound V r k)
    (n : r + (neighborsIn G R v).card + 1 ≤ R.card)
    (a : v ∈ R) (b : w ∈ R) (ne : v ≠ w) (na : ¬ G.Adj v w) : k ≤ (neighborsIn G R w).card := by
  have m : w ∈ dual G R v := mem_dual.mpr ⟨b,ne.symm,na⟩
  have := dual_size (G := G) a
  exact (lo (h.away a) (by omega) m).trans
    (card_le_card (filter_subset_filter _ sdiff_subset))

omit [Fintype V] in
theorem GoodOn.high_other (c : GoodOn G R A B) (bad : ¬ FreeIn G R 11)
    (lo : DegreeBound V r 7) (n : r + 7 ≤ R.card) (a : v ∈ R) (b : w ∈ R) (ne : v ≠ w) (na : ¬ G.Adj v w)
    (low : (neighborsIn (augment G A) R v).card ≤ 6) :
    7 ≤ (neighborsIn (augment G A) R w).card :=
  (c.augmented_thin (k := 10) bad).opposite lo (by omega) a b ne
    (fun t => na (augment_le c.red t))

theorem protected_switch (hk : G.CliqueFree 4) (lo : DegreeBound V r 7)
    (odd : r = 41 ∨ r = 43) (n : r + 7 ≤ R.card)
    (p : ProtectedAt G R v) (q : ProtectedAt G R w) (ne : v ≠ w) (na : ¬ G.Adj v w)
    (c : GoodOn G R A B) (small : (neighborsIn (augment G A) R v).card ≤ 6)
    (bad : ¬ FreeIn G R 11) : False := by
  obtain ⟨b,d,f⟩ := q
  obtain ⟨a,dv,fv⟩ := p
  have high := c.high_other bad lo n a b ne na small
  have sum := combined_degree c b
  have five : 5 ≤ (neighborsIn (augment G B) R w).card := by
    have away := (c.flip.augmented_thin (k := 10) bad).away b
    have t := dual_size (G := augment G B) b
    have := away.excludes (lo.excludes_two_more odd _)
    omega
  have tight : 13 ≤ (neighborsIn G R w).card + (R.filter (Lone G w)).card := by
    by_cases six : 6 ≤ (neighborsIn (augment G B) R w).card
    · omega
    have large := (c.flip.augmented_thin (k := 10) bad).opposite lo.next
      (v := w) (by omega) b a ne.symm (fun t => na (augment_le c.blue t).symm)
    have sides := combined_degree c a
    have big := (c.augmented_thin (k := 10) bad).opposite lo.next
      (v := v) (by omega) a b ne (fun t => na (augment_le c.red t))
    omega
  have count := live_size G R w
  have sz : (liveLink G R w).card = 5 := by omega
  have s : liveLink G R w ⊆ neighborsIn G R w := sdiff_subset
  have nr : ∃ x ∈ liveLink G R w, ∃ y ∈ liveLink G R w, A.Adj x y := by
    by_contra! none
    have r : Independent A (liveLink G R w \ ∅) := by
      rw [sdiff_empty]
      exact fun _ _ i j => none _ i _ j
    obtain ⟨C,D,h,e,_⟩ := c.flip.repaint (K := ∅) (by simp [Independent]) r ne na
    have u := (h.augmented_thin (k := 10) bad).away b
    have := u.excludes (lo.excludes_two_more odd _)
    have := dual_size (G := augment G C) b
    rw [card_empty] at e
    omega
  obtain ⟨x,i,y,j,xy⟩ := nr
  have t : TriangleFreeOn G (liveLink G R w) := fun _ _ _ l r u =>
    (neighborhood_free G hk R w).1 (s l) (s r) (s u)
  have inc : liveLink G R w ⊆ R := s.trans (filter_subset _ _)
  obtain ⟨K,_,cheap,red,blue⟩ := split_five t sz c.blue i j (c.red xy)
    (c.disjoint (inc i) (inc j) xy)
  obtain ⟨C,D,h,cost,kept⟩ := c.repaint (red.subgraph c.red) blue ne na
  have := h.high_other bad lo n a b ne na (kept.trans small)
  omega

theorem protected_eleven (hk : G.CliqueFree 4) (bd : Bounded G) (lo : DegreeBound V r 7)
    (odd : r = 41 ∨ r = 43) (n : r + 7 ≤ R.card)
    (p : ProtectedAt G R v) (q : ProtectedAt G R w) (ne : v ≠ w) (na : ¬ G.Adj v w) :
    FreeIn G R 11 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    by_cases small : (neighborsIn (augment G A) R v).card ≤ 6
    · exact protected_switch hk lo odd n p q ne na c small bad
    have := combined_degree c p.1
    have := p.2.1
    have := p.2.2
    exact protected_switch hk lo odd n p q ne na c.flip (by omega) bad
  · exact eleven_of_uncolored hk bd (by omega) col

theorem finish_protected (hk : G.CliqueFree 4) (bd : Bounded G) (core : Core G F)
    (lo : DegreeBound V r 7) (odd : r = 41 ∨ r = 43) (n : r + 22 ≤ Fintype.card V) : HasFree G 13 := by
  cases cut_plan core hk bd with
  | pair u v z U e l hz f other size =>
    obtain ⟨w,hw,g,ne⟩ := other
    have m : u ∈ ({u,v} : Finset V) := mem_insert_self _ _
    have p := core_protected core hk bd l m hz f
    have q := core_protected core hk bd l m hw g
    have na : ¬ G.Adj z w := (l.2 u m).2
      (mem_neighbors.mpr ⟨mem_union.mpr (.inr hz),core.1 f⟩)
      (mem_neighbors.mpr ⟨mem_union.mpr (.inr hw),core.1 g⟩)
    obtain ⟨I,i,t,j⟩ := protected_eleven hk bd lo odd (by omega) p q ne na
    obtain ⟨ok,sz⟩ := glue G l i j
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star A U a l keep size =>
    obtain ⟨x,m,z,i,f⟩ := keep
    have p := core_protected core hk bd l m i f
    obtain ⟨I,s,t,j⟩ := protected_ten hk lo (by omega) (by omega) p
    obtain ⟨ok,sz⟩ := glue G l s j
    exact ⟨A ∪ I,by omega,ok⟩

/-- No Ramsey assumption or finite census is needed at orders 65 and 66. -/
theorem bound_from_65 (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 65 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core => finish_protected hk bd core degree43 (.inr rfl) n

end Erdos151
