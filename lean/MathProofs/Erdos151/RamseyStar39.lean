import MathProofs.Erdos151.RamseyLockedWings
import MathProofs.Erdos151.RamseyPair46

/-! At order 39 a failed exchange forces the three closed
neighborhoods together to occupy at most 24 vertices. Restore the
whole complement and use the three active vertices at order 40. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {A B R : Finset V} {a b c x y z : V}

theorem extend_legal (l : Legal G A R) (dis : Disjoint A B)
    (no : ∀ v ∈ A, ∀ w ∈ B, ¬ G.Adj v w) : Legal G A (R ∪ B) := by
  refine ⟨disjoint_union_right.mpr ⟨l.1,dis⟩,?_⟩
  intro v i
  have keep : neighborsIn G (A ∪ (R ∪ B)) v ⊆ neighborsIn G (A ∪ R) v := by
    intro w m
    obtain ⟨j,e⟩ := mem_neighbors.mp m
    rw [← union_assoc] at j
    exact mem_neighbors.mpr ⟨(mem_union.mp j).resolve_right (fun k => no v i w k e),e⟩
  exact ⟨fun w j f => (l.2 v i).1 w
    (mem_neighbors.mp (keep (mem_neighbors.mpr ⟨j,f.1⟩))).1 f,(l.2 v i).2.subset keep⟩

variable [Fintype V]

set_option maxHeartbeats 800000 in
theorem Locked.outside (lock : Locked G F b a c z) (core : Core G F)
    (hk : G.CliqueFree 4) (bd : Bounded G) (ba : F.Adj b a) (bc : F.Adj b c) (bz : F.Adj b z)
    (i : x ∈ pool G F univ a b) (cx : ¬ G.Adj c x)
    (j : y ∈ pool G F univ c b) (ay : ¬ G.Adj a y) :
    ∃ B : Finset V, Fintype.card V ≤ B.card + 24 ∧ Disjoint {b,a,c} B ∧
      Disjoint {z,x,y} B ∧ ∀ v ∈ ({b,a,c} : Finset V), ∀ w ∈ B, ¬ G.Adj v w := by
  let H := insert b (N G b)
  let E := (N G a \ N F a) ∪ (N G c \ N F c)
  let T := pool G F univ a b ∩ pool G F univ c b
  let D := (H ∪ E) ∪ insert x (insert y T)
  let B := univ \ D
  have cost : D.card ≤ 24 := by
    have h : H.card ≤ 13 := (card_insert_le b (N G b)).trans (Nat.add_le_add_right (bd b) 1)
    have e : E.card ≤ 8 := (card_union_le _ _).trans
      (Nat.add_le_add (outside_four core hk bd ba.symm) (outside_four core hk bd bc.symm))
    have t : T.card ≤ 1 := lock.common core hk i cx
    have := card_union_le H E
    have := card_insert_le y T
    have := card_insert_le x (insert y T)
    have d : D.card ≤ (H ∪ E).card + (insert x (insert y T)).card := card_union_le _ _
    omega
  have away {w} (u : w ∈ B) : w ∉ H ∧ w ∉ E ∧ w ≠ x ∧ w ≠ y ∧ w ∉ T := by
    have out := (mem_sdiff.mp u).2
    simp only [D,mem_union,mem_insert,not_or] at out
    exact ⟨out.1.1,out.1.2,out.2⟩
  refine ⟨B,?_,?_,?_,?_⟩
  · unfold B
    rw [card_sdiff_of_subset (subset_univ D),card_univ]
    omega
  · apply disjoint_left.mpr
    intro w m u
    apply (away u).1
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_N.mpr (core.1 ba))
    exact mem_insert_of_mem (mem_N.mpr (core.1 bc))
  · apply disjoint_left.mpr
    intro w m u
    obtain ⟨h,_,dx,dy,_⟩ := away u
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|p|p
    · exact h (mem_insert_of_mem (mem_N.mpr (core.1 bz)))
    · exact dx p
    exact dy p
  intro v m w u
  obtain ⟨h,e,dx,dy,t⟩ := away u
  have wb : w ≠ b := fun eq => h (mem_insert.mpr (.inl eq))
  have bw : ¬ G.Adj b w := fun f => h (mem_insert_of_mem (mem_N.mpr f))
  have left (f : G.Adj a w) : w ∈ pool G F univ a b := by
    refine mem_pool.mpr ⟨wb,?_,bw⟩
    by_contra no
    exact e (mem_union_left _ (mem_sdiff.mpr ⟨mem_N.mpr f,fun g => no (mem_N.mp g)⟩))
  have right (f : G.Adj c w) : w ∈ pool G F univ c b := by
    refine mem_pool.mpr ⟨wb,?_,bw⟩
    by_contra no
    exact e (mem_union_right _ (mem_sdiff.mpr ⟨mem_N.mpr f,fun g => no (mem_N.mp g)⟩))
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact bw
  · intro f
    exact dx (lock.unique core hk bz i cx j ay (left f)
      (fun g => t (mem_inter.mpr ⟨left f,right g⟩)))
  intro g
  exact dy (lock.flip.unique core hk bz j ay i cx (right g)
    (fun f => t (mem_inter.mpr ⟨left f,right g⟩)))

set_option maxHeartbeats 800000 in
theorem star39 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (ba : F.Adj b a) (bc : F.Adj b c) (l : Legal G {b,a,c} R) (m : z ∈ R) (bz : F.Adj b z)
    (left : ∀ w ∈ R, G.Adj a w → F.Adj a w)
    (right : ∀ w ∈ R, G.Adj c w → F.Adj c w)
    (n : 39 ≤ R.card) (order : 61 ≤ Fintype.card V) :
    ∃ U, Legal G {b,a,c} U ∧ FreeIn G U 10 := by
  by_contra bad
  have clique {S : Finset V} (legal : Legal G {b,a,c} S) (size : 39 ≤ S.card) :
      G.IsClique (↑(active F S) : Set V) := by
    intro u i v j ne
    by_contra no
    exact bad ⟨S,legal,double39 core hk bd size i j ne no⟩
  have small : (active F R).card ≤ 3 := by
    by_contra! many
    obtain ⟨T,s,t⟩ := exists_subset_card_eq (show 4 ≤ (active F R).card by omega)
    exact hk T ⟨fun _ i _ j ne => clique l n (s i) (s j) ne,t⟩
  have lock : Locked G F b a c z := by
    intro W t ex p q
    obtain ⟨U,h,size,kept⟩ := install_wings core ba bc l m bz left right t ex p q
    exact fun _ i _ j ne => clique h (by omega) (kept i) (kept j) ne
  obtain ⟨x,i,cx⟩ := lock.exclusive core hk ba
  obtain ⟨y,j,ay⟩ := lock.flip.exclusive core hk bc
  obtain ⟨t,ex,p,q⟩ := cross_wings core i cx j ay
  obtain ⟨U,h,_,kept⟩ := install_wings core ba bc l m bz left right t ex p q
  obtain ⟨B,size,dis,sep,miss⟩ := lock.outside core hk bd ba bc bz i cx j ay
  let J : Finset V := {z,x,y}
  have three : J.card = 3 := by
    have out : z ∉ ({x,y} : Finset V) := fun u => (ex z u).2.1 (core.1 bz)
    unfold J
    rw [card_insert_of_notMem out,t]
  have legal := extend_legal (h.trim (kept.trans (active_sub F U))) dis miss
  have big : 40 ≤ (J ∪ B).card := by
    rw [card_union_of_disjoint (show Disjoint J B from sep),three]
    omega
  have sub : J ⊆ active F (J ∪ B) := fun w r =>
    mem_active.mpr ⟨mem_union_left _ r,(mem_active.mp (kept r)).2⟩
  exact bad ⟨J ∪ B,legal,StarCutoffs.three_active .sharp core hk bd big
    (three.ge.trans (card_le_card sub))⟩

end Erdos151.ActiveCuts
