import MathProofs.Erdos151.RamseyWingPair
import MathProofs.Erdos151.RamseyDoubleTransfer

/-! In a failed transfer at order 40 or 41 there are at most two active
vertices. Remove the one possible active vertex besides the retained
center neighbor, then insert a new pair for the leaves. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {R S W : Finset V} {a b c z : V}

variable [Fintype V]

variable {offset : ℕ}

set_option maxHeartbeats 800000 in
theorem StarCutoffs.three_active (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 40+offset ≤ R.card) (many : 3 ≤ (active F R).card) : FreeIn G R 10 := by
  by_contra bad
  have clique {x y} (i : x ∈ active F R) (j : y ∈ active F R) (ne : x ≠ y) : G.Adj x y :=
    Classical.byContradiction fun f => bad (cuts.double_ten core hk bd n i j ne f)
  obtain ⟨T,s,t⟩ := exists_subset_card_eq many
  obtain ⟨x,y,w,xy,xw,yw,rfl⟩ := card_eq_three.mp t
  have i := s (mem_insert_self _ _)
  have j : y ∈ active F R := s (by simp)
  have k : w ∈ active F R := s (by simp)
  obtain ⟨u,v,e⟩ := mem_active.mp i
  have few : (neighborsIn F R x).card ≤ 2 := by
    by_contra! big
    obtain ⟨J,h,sz,ind⟩ := pair_of_three (link core.1 hk R x) big
    have sub : J ⊆ active F R := by
      intro r m
      obtain ⟨p,q⟩ := mem_neighbors.mp (h m)
      exact mem_active.mpr ⟨p,x,q.symm⟩
    have count : 1 < J.card := by omega
    obtain ⟨r,l,d,o,ne⟩ := one_lt_card.mp count
    exact ind l o (clique (sub l) (sub o) ne)
  have p := quiet_exceptional (Z := {x}) hk (mem_singleton_self _)
    (singleton_subset_iff.mpr u) (by
      intro d r l g h _ f
      exact (f.ne ((mem_singleton.mp g).trans (mem_singleton.mp h).symm)).elim)
    (fun d g _ => cuts.low_ten hk n bad d g)
  have := quiet_degree (k := 8) bad cuts.nine u p
  have pos : 0 < (liveLink G R x).card := by
    have m := active_sub F R j
    exact card_pos.mpr ⟨y,mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨m,clique i j xy⟩,
      fun f => (mem_filter.mp f).2.2 ⟨w,clique i k xw,clique j k yw⟩⟩⟩
  have := live_size G R x
  have := active_degree core hk bd e R
  exact bad (descend (m := 34+offset) (k := 9) core hk bd u e (by omega) (by omega)
    (by omega) (by omega) (by omega) fun _ _ sz act =>
      cuts.single_nine core hk bd sz.ge act)

omit [Fintype V] in
theorem leaf_after {A : Finset V} (l : Legal G A R) (i : a ∈ A) (sub : S ⊆ R)
    (old : neighborsIn G (A ∪ S) a ⊆ {b}) (ex : Exterior G F b W) (safe : SafeAt G a W) :
    (∀ w ∈ A ∪ (S ∪ W), ¬ Lone G a w) ∧ Independent G (neighborsIn G (A ∪ (S ∪ W)) a) := by
  have sep : Independent G (insert b (neighborsIn G W a)) :=
    safe.2.insert_of fun _ m => (ex _ (mem_neighbors.mp m).1).2.1
  have split {w} (m : w ∈ A ∪ (S ∪ W)) : w ∈ A ∪ S ∨ w ∈ W := by
    rw [← union_assoc] at m
    exact mem_union.mp m
  constructor
  · intro w m
    exact (split m).elim (fun j => (l.2 a i).1 w (union_subset_union (Subset.refl _) sub j))
      (safe.1 w)
  apply sep.subset
  intro w m
  obtain ⟨j,f⟩ := mem_neighbors.mp m
  rcases split j with r|r
  · exact mem_insert.mpr (.inl (mem_singleton.mp (old (mem_neighbors.mpr ⟨r,f⟩))))
  exact mem_insert_of_mem (mem_neighbors.mpr ⟨r,f⟩)

set_option maxHeartbeats 800000 in
theorem install_wings (core : Core G F)
    (ba : F.Adj b a) (bc : F.Adj b c) (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
    (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
    (right : ∀ w ∈ R, G.Adj c w → F.Adj c w)
    (t : W.card = 2) (ex : Exterior G F b W) (p : SafeAt G a W) (q : SafeAt G c W) :
    ∃ U, Legal G {b,a,c} U ∧ R.card + 3 = U.card + (active F R).card ∧
      insert z W ⊆ active F U := by
  let A : Finset V := {b,a,c}
  let S := insert z (R \ active F R)
  have sub : S ⊆ R := insert_subset m sdiff_subset
  have dis : Disjoint S W := by
    apply disjoint_left.mpr
    intro w i j
    obtain ⟨_,no,h⟩ := ex w j
    rcases mem_insert.mp i with rfl|r
    · exact no (core.1 bz)
    exact (mem_sdiff.mp r).2 (mem_active.mpr ⟨(mem_sdiff.mp r).1,h⟩)
  have size : R.card + 3 = (S ∪ W).card + (active F R).card := by
    have := card_le_card (active_sub F R)
    have az : z ∈ active F R := mem_active.mpr ⟨m,b,bz.symm⟩
    have out : z ∉ R \ active F R := fun i => (mem_sdiff.mp i).2 az
    rw [card_union_of_disjoint dis,t]
    unfold S
    rw [card_insert_of_notMem out,card_sdiff_of_subset (active_sub F R)]
    omega
  have ib : b ∈ A := mem_insert_self _ _
  have ia : a ∈ A := by simp [A]
  have ic : c ∈ A := by simp [A]
  have base : neighborsIn G A b ⊆ neighborsIn G (A ∪ R) b :=
    filter_subset_filter _ subset_union_left
  have adj {v} (i : v ∈ A) (ne : v ≠ b) : v ∈ neighborsIn G A b := by
    refine mem_neighbors.mpr ⟨i,?_⟩
    simp only [A,mem_insert,mem_singleton] at i
    rcases i.resolve_left ne with rfl|rfl
    · exact core.1 ba
    exact core.1 bc
  have old {v} (i : v ∈ A) (ne : v ≠ b) (h : ∀ w ∈ R, G.Adj v w → F.Adj v w) :
      neighborsIn G (A ∪ S) v ⊆ {b} := by
    intro w j
    obtain ⟨u,e⟩ := mem_neighbors.mp j
    apply mem_singleton.mpr
    by_contra nw
    have miss (t : w ∈ neighborsIn G (A ∪ R) b) := (l.2 b ib).2 (base (adj i ne)) t
    rcases mem_union.mp u with r|r
    · exact miss (base (adj r nw)) e
    rcases mem_insert.mp r with rfl|r
    · exact miss (mem_neighbors.mpr ⟨mem_union_right _ m,core.1 bz⟩) e
    obtain ⟨d,o⟩ := mem_sdiff.mp r
    exact o (mem_active.mpr ⟨d,v,(h w d e).symm⟩)
  have kept : insert z W ⊆ active F (S ∪ W) := by
    refine insert_subset (mem_active.mpr ⟨mem_union_left _ (mem_insert_self _ _),b,bz.symm⟩) ?_
    intro w j
    exact mem_active.mpr ⟨mem_union_right _ j,(ex w j).2.2⟩
  refine ⟨S ∪ W,⟨?_,?_⟩,size,kept⟩
  · apply disjoint_left.mpr
    intro w i j
    rcases mem_union.mp j with r|r
    · exact disjoint_left.mp l.1 i (sub r)
    exact (ex w r).2.1 (mem_neighbors.mp (adj i (ex w r).1)).2
  intro v i
  simp only [mem_insert,mem_singleton] at i
  rcases i with center|rfl|rfl
  · subst v
    have keep : neighborsIn G (A ∪ (S ∪ W)) b ⊆ neighborsIn G (A ∪ R) b := by
      intro w j
      obtain ⟨r,e⟩ := mem_neighbors.mp j
      rw [← union_assoc] at r
      have h := (mem_union.mp r).resolve_right fun t => (ex w t).2.1 e
      exact mem_neighbors.mpr ⟨union_subset_union (Subset.refl _) sub h,e⟩
    exact ⟨fun w j f => (l.2 b ib).1 w
      (mem_neighbors.mp (keep (mem_neighbors.mpr ⟨j,f.1⟩))).1 f,(l.2 b ib).2.subset keep⟩
  · exact leaf_after l ia sub (old ia ba.ne.symm left) ex p
  exact leaf_after l ic sub (old ic bc.ne.symm right) ex q

theorem replace_wings (core : Core G F) (hk : G.CliqueFree 4)
    (ba : F.Adj b a) (bc : F.Adj b c) (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
    (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
    (right : ∀ w ∈ R, G.Adj c w → F.Adj c w)
    (small : (active F R).card ≤ 2) :
    ∃ U, Legal G {b,a,c} U ∧ R.card + 1 ≤ U.card ∧ ActiveIn F U := by
  obtain ⟨W,t,ex,p,q⟩ := wing_pair core hk ba bc
  obtain ⟨U,j,size,kept⟩ := install_wings core ba bc l m bz left right t ex p q
  exact ⟨U,j,by omega,z,(mem_active.mp (kept (mem_insert_self _ _)))⟩

theorem StarCutoffs.star (cuts : StarCutoffs V offset)
    (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (ba : F.Adj b a) (bc : F.Adj b c) (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
    (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
    (right : ∀ w ∈ R, G.Adj c w → F.Adj c w) (n : 40+offset ≤ R.card) :
    ∃ U, Legal G {b,a,c} U ∧ FreeIn G U 10 := by
  by_cases big : 3 ≤ (active F R).card
  · exact ⟨R,l,cuts.three_active core hk bd n big⟩
  obtain ⟨U,j,t,h⟩ := replace_wings core hk ba bc l m bz left right (by omega)
  exact ⟨U,j,cuts.single_ten core hk bd (by omega) h⟩

theorem three_active (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 41 ≤ R.card) (many : 3 ≤ (active F R).card) : FreeIn G R 10 :=
  StarCutoffs.three_active .counting core hk bd n many

theorem star41 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (ba : F.Adj b a) (bc : F.Adj b c) (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
    (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
    (right : ∀ w ∈ R, G.Adj c w → F.Adj c w) (n : 41 ≤ R.card) :
    ∃ U, Legal G {b,a,c} U ∧ FreeIn G U 10 :=
  StarCutoffs.star .counting core hk bd ba bc l m bz left right n

end Erdos151.ActiveCuts
