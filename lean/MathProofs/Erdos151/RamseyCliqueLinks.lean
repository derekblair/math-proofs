import MathProofs.Erdos151.CliqueLinks
import MathProofs.Erdos151.RamseyFourCliques

/-! A four-clique without a determining pair can still be removed
at a vertex of live degree five. At six it suffices that the vertex
lies in just this four-clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {Q : Finset V} {x : V}

def UniqueFourAt (G : SimpleGraph V) (Q : Finset V) (x : V) : Prop :=
  ∀ T : Finset V, G.IsNClique 4 T → x ∈ T → T ⊆ Q

theorem UniqueFourAt.triangle (only : UniqueFourAt G Q x) {u v w : V}
    (xu : G.Adj x u) (xv : G.Adj x v) (xw : G.Adj x w)
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) : w ∈ Q := by
  have tri : G.IsNClique 3 {u,v,w} := G.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩
  have join : ∀ z ∈ ({u,v,w} : Finset V), G.Adj x z := by
    intro z m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact xu
    · exact xv
    exact xw
  exact only _ (tri.insert (a := x) join) (mem_insert_self _ _) (by simp)

variable [Fintype V]

def outsiders (G : SimpleGraph V) (Q : Finset V) (x : V) := liveLink G univ x \ Q

theorem mem_outsiders {w : V} :
    w ∈ outsiders G Q x ↔ G.Adj x w ∧ ¬ Lone G x w ∧ w ∉ Q := by
  simp only [outsiders,liveLink,mem_sdiff,mem_neighbors,mem_filter,mem_univ,true_and,and_assoc]

theorem outside_of_triangle {w y : V} (a : G.Adj x w) (b : G.Adj x y) (e : G.Adj y w)
    (out : w ∉ Q) : w ∈ outsiders G Q x :=
  mem_outsiders.mpr ⟨a,fun h => h.2 ⟨y,b,e.symm⟩,out⟩

theorem outside_bound (q : G.IsNClique 4 Q) (i : x ∈ Q) :
    (outsiders G Q x).card + 3 ≤ (liveLink G univ x).card := by
  let P := Q.erase x
  have size : P.card = 3 := by unfold P; rw [card_erase_of_mem i,q.2]
  have xp {y} (j : y ∈ P) : G.Adj x y := q.1 i (mem_erase.mp j).2 (mem_erase.mp j).1.symm
  have sub : P ⊆ liveLink G univ x := by
    intro y j
    obtain ⟨z,k,ne⟩ := exists_mem_ne (show 1 < P.card by omega) y
    have edge := q.1 (mem_erase.mp j).2 (mem_erase.mp k).2 ne.symm
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,xp j⟩,
      fun f => (mem_filter.mp f).2.2 ⟨z,xp k,edge⟩⟩
  have dis : Disjoint (outsiders G Q x) P :=
    disjoint_left.mpr fun _ m j => (mem_outsiders.mp m).2.2 (mem_erase.mp j).2
  have bound := card_le_card (union_subset
    (show outsiders G Q x ⊆ liveLink G univ x from sdiff_subset) sub)
  rwa [card_union_of_disjoint dis,size] at bound

/-- Each partner sees exactly one of three outsiders and misses the
edge on the remaining two. The first two conclusions describe the
common neighbors of the pair outside Q. -/
theorem outside_pair {y : V} (q : G.IsNClique 4 Q) (bad : ¬ Determined G Q)
    (i : x ∈ Q) (j : y ∈ Q) (ne : x ≠ y) (low : (liveLink G univ x).card ≤ 6)
    (fail : ¬ MissedIndependent G x y) :
    ∃ w ∈ outsiders G Q x, G.Adj y w ∧
      (∀ v ∈ outsiders G Q x, G.Adj y v → v = w) ∧ (outsiders G Q x).card = 3 ∧
      G.IsClique (↑((outsiders G Q x).erase w) : Set V) := by
  let D := outsiders G Q x
  have xy := q.1 i j ne
  obtain ⟨w,m,yw⟩ : ∃ w ∈ D, G.Adj y w := by
    by_contra miss
    apply bad
    refine ⟨x,i,y,j,ne,?_⟩
    intro z k v a b zv
    by_cases r : v ∈ Q
    · exact q.1 k r zv
    exact (miss ⟨v,outside_of_triangle a xy b r,b⟩).elim
  unfold MissedIndependent at fail
  push Not at fail
  obtain ⟨a,b,xa,xb,ma,mb,ab⟩ := fail
  have outside {u v} (p : G.Adj x u) (r : G.Adj x v) (e : G.Adj u v)
      (mu : ¬ G.Adj y u) (mv : ¬ G.Adj y v) : u ∈ D.erase w := by
    refine mem_erase.mpr ⟨fun eq => mu (eq.symm ▸ yw),outside_of_triangle p r e.symm ?_⟩
    intro uQ
    exact mu (q.1 j uQ (fun eq => mv (eq.symm ▸ e)))
  have aj := outside xa xb ab ma mb
  have bj := outside xb xa ab.symm mb ma
  have small : D.card ≤ 3 := by
    have := outside_bound q i
    unfold D
    omega
  have sub : ({a,b} : Finset V) ⊆ D.erase w := insert_subset aj (singleton_subset_iff.mpr bj)
  have sz := card_le_card sub
  rw [card_erase_of_mem m,card_pair_eq_two_iff.mpr ab.ne] at sz
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem m,card_pair_eq_two_iff.mpr ab.ne]
    omega)
  refine ⟨w,m,yw,?_,show D.card = 3 by omega,?_⟩
  · intro v h e
    by_contra nv
    have mem : v ∈ D.erase w := mem_erase.mpr ⟨nv,h⟩
    rw [← eq,mem_insert,mem_singleton] at mem
    exact mem.elim (fun f => ma (f ▸ e)) (fun f => mb (f ▸ e))
  change G.IsClique (↑(D.erase w) : Set V)
  rw [← eq]
  intro u h v k uv
  change u ∈ ({a,b} : Finset V) at h
  change v ∈ ({a,b} : Finset V) at k
  simp only [mem_insert,mem_singleton] at h k
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact (uv rfl).elim
  · exact ab
  · exact ab.symm
  exact (uv rfl).elim

set_option maxHeartbeats 800000 in
theorem partner_of_low (q : G.IsNClique 4 Q) (bad : ¬ Determined G Q) (i : x ∈ Q)
    (low : (liveLink G univ x).card ≤ 5 ∨
      (liveLink G univ x).card ≤ 6 ∧ UniqueFourAt G Q x) :
    ∃ y ∈ Q, x ≠ y ∧ MissedIndependent G x y := by
  let P := Q.erase x
  let D := outsiders G Q x
  have size : P.card = 3 := by unfold P; rw [card_erase_of_mem i,q.2]
  have xp {y} (j : y ∈ P) : G.Adj x y := q.1 i (mem_erase.mp j).2 (mem_erase.mp j).1.symm
  have pair {y z} (j : y ∈ P) (k : z ∈ P) (ne : y ≠ z) : G.Adj y z :=
    q.1 (mem_erase.mp j).2 (mem_erase.mp k).2 ne
  have xd {w} (m : w ∈ D) : G.Adj x w := (mem_outsiders.mp m).1
  have out {w} (m : w ∈ D) : w ∉ Q := (mem_outsiders.mp m).2.2
  have cap : (liveLink G univ x).card ≤ 6 := by omega
  by_contra none
  have pick (y) (j : y ∈ P) := outside_pair q bad i (mem_erase.mp j).2 (xp j).ne cap
    (fun sep => none ⟨y,(mem_erase.mp j).2,(xp j).ne,sep⟩)
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp size
  have ma : a ∈ P := by rw [eq]; simp
  have mb : b ∈ P := by rw [eq]; simp
  have mc : c ∈ P := by rw [eq]; simp
  obtain ⟨u,du,au,_,three,cu⟩ := pick a ma
  obtain ⟨v,dv,bv,_,_,cv⟩ := pick b mb
  obtain ⟨w,dw,cw,_,_,cw'⟩ := pick c mc
  have := outside_bound q i
  have only := (low.resolve_left (by omega)).2
  have distinct {y z r s} (j : y ∈ P) (k : z ∈ P) (ne : y ≠ z) (m : r ∈ D)
      (yr : G.Adj y r) (zs : G.Adj z s) : r ≠ s := by
    rintro rfl
    exact out m (only.triangle (xp j) (xp k) (xd m) (pair j k ne) yr zs)
  have uv := distinct ma mb ab du au bv
  have uw := distinct ma mc ac du au cw
  have vw := distinct mb mc bc dv bv cw
  exact out dw (only.triangle (xd du) (xd dv) (xd dw)
    (cw' (mem_erase.mpr ⟨uw,du⟩) (mem_erase.mpr ⟨vw,dv⟩) uv)
    (cv (mem_erase.mpr ⟨uv,du⟩) (mem_erase.mpr ⟨vw.symm,dw⟩) uw)
    (cu (mem_erase.mpr ⟨uv.symm,dv⟩) (mem_erase.mpr ⟨uw.symm,dw⟩) vw))

theorem PairOrLink.of_low
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Determined G Q →
      ∃ x ∈ Q, (liveLink G univ x).card ≤ 5 ∨
        (liveLink G univ x).card ≤ 6 ∧ UniqueFourAt G Q x) : PairOrLink G := by
  intro Q q
  by_cases good : Determined G Q
  · exact Or.inl good
  obtain ⟨x,i,p⟩ := low Q q good
  exact Or.inr ⟨x,i,partner_of_low q good i p⟩

theorem bound_of_pair_or_link (G : SimpleGraph V) (p : PairOrLink G)
    (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  p.reduce.transfer fun H _ hk => free_of_forces13 H hk h

theorem bound_of_live_five (G : SimpleGraph V)
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ∃ x ∈ Q, (liveLink G univ x).card ≤ 5)
    (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_of_pair_or_link G ?_ h
  apply PairOrLink.of_low
  intro Q q _
  obtain ⟨x,i,p⟩ := low Q q
  exact ⟨x,i,Or.inl p⟩

end Erdos151
