import MathProofs.Erdos151.RamseyDoubleTransfer

/-! Keep the whole nonneighborhood of an anchor. At the second anchor,
either retain an independent pair or choose one of two possible partners
for the first anchor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {R J : Finset V} {x y z : V}

theorem active_pair_of_keep (s : J ⊆ neighborsIn F R x) (ind : Independent G J)
    (many : 2 ≤ J.card) {U : Finset V} (keep : J ⊆ U) :
    ∃ v ∈ active F U, ∃ w ∈ active F U, v ≠ w ∧ ¬ G.Adj v w := by
  have live (v) (i : v ∈ J) : v ∈ active F U :=
    mem_active.mpr ⟨keep i,x,(mem_neighbors.mp (s i)).2.symm⟩
  obtain ⟨v,i,w,j,ne⟩ := one_lt_card.mp many
  exact ⟨v,live v i,w,live w j,ne,ind i j⟩

theorem nonedge_pair (no : ¬ G.Adj x y) : Independent G {x,y} :=
  (one_independent G y).insert_of fun _ i => by rw [mem_singleton.mp i]; exact no

variable [Fintype V]

omit [Fintype V] in
theorem keep_live (u : x ∈ R) (j : J ⊆ liveLink G R x)
    (ind : Independent G J) :
    (dual G R x ∪ J) ⊆ R ∧ Legal G {x} (dual G R x ∪ J) ∧
    (dual G R x ∪ J).card + (neighborsIn G R x).card + 1 = R.card + J.card := by
  have inc : J ⊆ neighborsIn G R x := j.trans sdiff_subset
  have adj {v} (i : v ∈ J) := (mem_neighbors.mp (inc i)).2
  have dis : Disjoint (dual G R x) J :=
    disjoint_left.mpr fun _ i h => (mem_dual.mp i).2.2 (adj h)
  have keep : neighborsIn G ({x} ∪ (dual G R x ∪ J)) x ⊆ J := by
    intro w i
    obtain ⟨m,e⟩ := mem_neighbors.mp i
    have t := (mem_union.mp m).resolve_left fun a => e.ne (mem_singleton.mp a).symm
    exact (mem_union.mp t).resolve_left fun a => (mem_dual.mp a).2.2 e
  refine ⟨union_subset sdiff_subset (inc.trans (filter_subset _ _)),⟨?_,?_⟩,?_⟩
  · exact disjoint_singleton_left.mpr fun a => (mem_union.mp a).elim
      (fun i => (mem_dual.mp i).2.1 rfl) (fun i => (adj i).ne rfl)
  · intro v i
    rw [mem_singleton.mp i]
    refine ⟨?_,ind.subset keep⟩
    intro w m e
    have hit := keep (mem_neighbors.mpr ⟨m,e.1⟩)
    exact (mem_sdiff.mp (j hit)).2 (mem_filter.mpr ⟨(mem_neighbors.mp (inc hit)).1,e⟩)
  rw [card_union_of_disjoint dis]
  have := dual_size (G := G) u
  omega

theorem whole_anchor (core : Core G F) (u : x ∈ R) (j : J ⊆ neighborsIn F R x)
    (ind : Independent G J) :
    (dual G R x ∪ J) ⊆ R ∧ Legal G {x} (dual G R x ∪ J) ∧
    (dual G R x ∪ J).card + (neighborsIn G R x).card + 1 = R.card + J.card := by
  refine keep_live u ?_ ind
  intro v h
  obtain ⟨m,f⟩ := mem_neighbors.mp (j h)
  exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨m,core.1 f⟩,fun l => core.not_lone f (mem_filter.mp l).2⟩

omit [Fintype V] in
/-- The two possible partners of y in the link at x see each other.
If the second pool also spans an edge, some cross pair misses. -/
theorem cross_choice {P Q : Finset V} (hk : G.CliqueFree 4)
    (p : 2 ≤ P.card) (q : 2 ≤ Q.card)
    (edge : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → G.Adj i j) :
    (∃ I ⊆ Q, I.card = 2 ∧ Independent G I) ∨
      ∃ i ∈ P, ∃ j ∈ Q, ¬ G.Adj i j := by
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp p
  obtain ⟨c,k,d,l,cd⟩ := one_lt_card.mp q
  by_cases e : G.Adj c d
  · right
    by_contra! all
    have f := edge a i b j ne
    exact (neighborhood_free G hk {b,c,d} a).1
      (mem_neighbors.mpr ⟨mem_insert_self _ _,f⟩)
      (mem_neighbors.mpr ⟨by simp,all a i c k⟩)
      (mem_neighbors.mpr ⟨by simp,all a i d l⟩)
      (all b j c k) (all b j d l) e
  exact .inl ⟨{c,d},insert_subset k (singleton_subset_iff.mpr l),
    card_pair_eq_two_iff.mpr cd,nonedge_pair e⟩

variable {offset : ℕ}

set_option maxHeartbeats 1000000 in
theorem StarCutoffs.second_anchor (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 47+offset ≤ R.card) (u : x ∈ R) (d : (neighborsIn G R x).card ≤ 9)
    (many : 5 ≤ (neighborsIn F R x).card)
    (no : ¬ ∃ I ⊆ neighborsIn F R x, I.card = 3 ∧ Independent G I) :
    FreeIn G R 11 := by
  by_contra bad
  let L := neighborsIn F R x
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < L.card by exact lt_of_lt_of_le (by decide : 0 < 5) many)
  have tf := link core.1 hk R x
  have two := link_two tf many no i
  let P := dual G L v
  have p : 2 ≤ P.card := by
    have hi : (neighborsIn G L v).card ≤ 2 := by
      by_contra! high
      obtain ⟨I,j,t⟩ := exists_subset_card_eq (show 3 ≤ (neighborsIn G L v).card from high)
      exact no ⟨I,j.trans (filter_subset _ _),t,(neighbors_independent tf i).subset j⟩
    have := dual_size (G := G) i
    have size : 5 ≤ L.card := many
    unfold P
    omega
  have edge (a) (j : a ∈ P) (b) (k : b ∈ P) (ne : a ≠ b) : G.Adj a b := by
    obtain ⟨l,m,f⟩ := mem_dual.mp j
    obtain ⟨r,s,g⟩ := mem_dual.mp k
    by_contra ab
    apply no
    exact ⟨{v,a,b},insert_subset i (insert_subset l (singleton_subset_iff.mpr r)),
      triple_card m.symm s.symm ne,(nonedge_pair ab).insert_of (by
        intro w h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl
        · exact f
        exact g)⟩
  let U := dual G R x
  let Q := neighborsIn F U v
  have choose : ∃ w ∈ P, 2 ≤ Q.card →
      (∃ I ⊆ Q, I.card = 2 ∧ Independent G I) ∨ ∃ r ∈ Q, ¬ G.Adj w r := by
    by_cases m : 2 ≤ Q.card
    · rcases cross_choice hk p m edge with h|⟨w,j,r,k,g⟩
      · obtain ⟨w,j⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) p)
        exact ⟨w,j,fun _ => .inl h⟩
      exact ⟨w,j,fun _ => .inr ⟨r,k,g⟩⟩
    obtain ⟨w,j⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) p)
    exact ⟨w,j,fun a => (m a).elim⟩
  obtain ⟨w,j,choice⟩ := choose
  obtain ⟨k,ne,f⟩ := mem_dual.mp j
  have sub : ({v,w} : Finset V) ⊆ neighborsIn F R x := insert_subset i (singleton_subset_iff.mpr k)
  let S := U ∪ {v,w}
  obtain ⟨s,l,size⟩ := whole_anchor core u sub (nonedge_pair f)
  rw [card_pair_eq_two_iff.mpr ne.symm] at size
  have big : 39+offset ≤ S.card := by change 39+offset ≤ (dual G R x ∪ {v,w}).card; omega
  have m : v ∈ S := mem_union_right _ (mem_insert_self _ _)
  have b : w ∈ S := mem_union_right _ (by simp)
  have e := (mem_neighbors.mp i).2
  have ew := (mem_neighbors.mp k).2
  have live : ActiveIn F (dual G S v) := ⟨w,mem_dual.mpr ⟨b,ne,f⟩,x,ew.symm⟩
  have bound : (neighborsIn G S v).card ≤ 7 := by
    have := lost_neighbors (S := S) core.1 u s l m e
    have := degree_cap (k := 10) hk bad v
    omega
  apply bad
  apply free_anchor (S := S) u s l
  by_cases low : (neighborsIn G S v).card ≤ 5
  · have fits : 34+offset + (neighborsIn G S v).card ≤ S.card := by omega
    exact descend_pair (R := S) (k := 9) (m := 34+offset) core hk bd m e.symm live
      (by omega) (by omega) (fits.trans (Nat.le_succ _)) (.inr fits) fun _ _ sz a =>
        cuts.single_nine core hk bd sz.ge a
  have eq : neighborsIn F S v = Q := by
    ext r
    change r ∈ neighborsIn F (U ∪ {v,w}) v ↔ r ∈ neighborsIn F U v
    rw [mem_neighbors,mem_neighbors]
    refine ⟨?_,fun h => ⟨mem_union_left _ h.1,h.2⟩⟩
    intro h
    refine ⟨(mem_union.mp h.1).resolve_right ?_,h.2⟩
    intro a
    simp only [mem_insert,mem_singleton] at a
    rcases a with rfl|rfl
    · exact h.2.ne rfl
    exact f (core.1 h.2)
  have enough := active_degree core hk bd e.symm S
  rw [eq] at enough
  have keepPair (a : ∃ I ⊆ Q, I.card = 2 ∧ Independent G I) : FreeIn G S 10 := by
    obtain ⟨I,t,r,g⟩ := a
    rw [← eq] at t
    obtain ⟨T,o,h,sz,c⟩ := anchor_residual (m := 33+offset) core m t g (by omega) (by omega)
    obtain ⟨y,i',z,j',d',no'⟩ := active_pair_of_keep t g (by omega) h
    exact free_anchor m o c (cuts.double_nine core hk bd sz.ge i' j' d' no')
  rcases choice (by omega) with a|⟨r,t,g⟩
  · exact keepPair a
  by_cases high : 3 ≤ Q.card
  · rw [← eq] at high
    obtain ⟨I,a,h,o⟩ := pair_of_three (link core.1 hk S v) high
    rw [eq] at a
    exact keepPair ⟨I,a,h,o⟩
  rw [← eq] at t
  obtain ⟨h,c,rsize⟩ := whole_anchor core m (singleton_subset_iff.mpr t) (one_independent G r)
  rw [card_singleton] at rsize
  have wr : w ≠ r := by rintro rfl; exact f (core.1 (mem_neighbors.mp t).2)
  exact free_anchor m h c (cuts.double_nine (R := dual G S v ∪ {r}) core hk bd (by omega)
    (mem_active.mpr ⟨mem_union_left _ (mem_dual.mpr ⟨b,ne,f⟩),x,ew.symm⟩)
    (mem_active.mpr ⟨mem_union_right _ (mem_singleton_self _),v,(mem_neighbors.mp t).2.symm⟩)
    wr g)

/-- At degree at most seven retain a single active vertex. At eight
or nine retain two or three vertices, or use the second anchor. -/
theorem StarCutoffs.pair (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 47+offset ≤ R.card) (u : x ∈ R) (e : F.Adj x y) (other : ActiveIn F (dual G R x))
    (d : (neighborsIn G R x).card ≤ 9) : FreeIn G R 11 := by
  by_cases low : (neighborsIn G R x).card ≤ 7
  · exact descend_pair (k := 10) (m := 41+offset) core hk bd u e other (by omega) (by omega)
      (by omega) (by omega) fun _ _ sz a =>
        cuts.single_ten core hk bd sz.ge a
  have step (I) (i : I ⊆ neighborsIn F R x) (f : Independent G I)
      (big : 2 ≤ I.card) (small : I.card ≤ 3) (save : (neighborsIn G R x).card ≤ 6 + I.card) :
      FreeIn G R 11 := by
    obtain ⟨S,s,j,t,l⟩ := anchor_residual (m := 40+offset) core u i f (by omega) (by omega)
    obtain ⟨v,a,w,b,ne,no⟩ := active_pair_of_keep i f big j
    exact free_anchor u s l (cuts.double_ten core hk bd t.ge a b ne no)
  have := active_degree core hk bd e R
  by_cases eight : (neighborsIn G R x).card ≤ 8
  · obtain ⟨I,i,t,f⟩ := pair_of_three (link core.1 hk R x) (by omega)
    exact step I i f (by omega) (by omega) (by omega)
  by_cases triple : ∃ I ⊆ neighborsIn F R x, I.card = 3 ∧ Independent G I
  · obtain ⟨I,i,t,f⟩ := triple
    exact step I i f (by omega) (by omega) (by omega)
  exact cuts.second_anchor core hk bd n u d (by omega) triple

theorem pair_second (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 48 ≤ R.card) (u : x ∈ R) (d : (neighborsIn G R x).card ≤ 9)
    (many : 5 ≤ (neighborsIn F R x).card)
    (no : ¬ ∃ I ⊆ neighborsIn F R x, I.card = 3 ∧ Independent G I) :
    FreeIn G R 11 :=
  StarCutoffs.second_anchor .counting core hk bd n u d many no

theorem pair48 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 48 ≤ R.card) (u : x ∈ R) (e : F.Adj x y) (other : ActiveIn F (dual G R x))
    (d : (neighborsIn G R x).card ≤ 9) : FreeIn G R 11 :=
  StarCutoffs.pair .counting core hk bd n u e other d

end Erdos151.ActiveCuts
