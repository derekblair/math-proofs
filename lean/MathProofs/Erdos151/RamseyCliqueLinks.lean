import MathProofs.Erdos151.CliqueLinks
import MathProofs.Erdos151.RamseyFourCliques

/-! A four-clique without a determining pair can still be removed
at a vertex of live degree five. At six it suffices that the vertex
lies in just this four-clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {Q D : Finset V} {x : V}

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

private theorem remaining_edge {w a b : V} (small : D.card ≤ 3) (i : w ∈ D)
    (j : a ∈ D.erase w) (k : b ∈ D.erase w) (e : G.Adj a b) :
    G.IsClique (↑(D.erase w) : Set V) := by
  have sub : ({a,b} : Finset V) ⊆ D.erase w := insert_subset j (singleton_subset_iff.mpr k)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem i,card_pair_eq_two_iff.mpr e.ne]
    omega)
  rw [← eq]
  intro u m v n ne
  change u ∈ ({a,b} : Finset V) at m
  change v ∈ ({a,b} : Finset V) at n
  simp only [mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl
  · exact (ne rfl).elim
  · exact e
  · exact e.symm
  exact (ne rfl).elim

variable [Fintype V]

private theorem in_live {u v : V} (xu : G.Adj x u) (xv : G.Adj x v) (uv : G.Adj u v) :
    u ∈ liveLink G univ x :=
  mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,xu⟩,
    fun f => (mem_filter.mp f).2.2 ⟨v,xv,uv⟩⟩

set_option maxHeartbeats 800000 in
/-- Each partner must see an outsider and miss two adjacent outsiders. -/
theorem partner_of_low (q : G.IsNClique 4 Q) (bad : ¬ Determined G Q) (i : x ∈ Q)
    (low : (liveLink G univ x).card ≤ 5 ∨
      (liveLink G univ x).card ≤ 6 ∧ UniqueFourAt G Q x) :
    ∃ y ∈ Q, x ≠ y ∧ MissedIndependent G x y := by
  let P := Q.erase x
  let D := liveLink G univ x \ P
  have size : P.card = 3 := by unfold P; rw [card_erase_of_mem i,q.2]
  have xp {y} (j : y ∈ P) : G.Adj x y := q.1 i (mem_erase.mp j).2 (mem_erase.mp j).1.symm
  have pair {y z} (j : y ∈ P) (k : z ∈ P) (ne : y ≠ z) : G.Adj y z :=
    q.1 (mem_erase.mp j).2 (mem_erase.mp k).2 ne
  have sub : P ⊆ liveLink G univ x := by
    intro y j
    obtain ⟨z,k,ne⟩ := exists_mem_ne (show 1 < P.card by omega) y
    exact in_live (xp j) (xp k) (pair j k ne.symm)
  have count : D.card + P.card = (liveLink G univ x).card := card_sdiff_add_card_eq_card sub
  have small : D.card ≤ 3 := by omega
  have xd {w} (m : w ∈ D) : G.Adj x w :=
    (mem_neighbors.mp (mem_sdiff.mp (mem_sdiff.mp m).1).1).2
  have out {w} (m : w ∈ D) : w ∉ Q :=
    fun j => (mem_sdiff.mp m).2 (mem_erase.mpr ⟨(xd m).ne.symm,j⟩)
  by_contra none
  have pick (y) (j : y ∈ P) : ∃ w ∈ D, G.Adj y w ∧ D.card = 3 ∧
      G.IsClique (↑(D.erase w) : Set V) := by
    have xy := xp j
    obtain ⟨w,m,yw⟩ : ∃ w ∈ D, G.Adj y w := by
      by_contra miss
      apply bad
      refine ⟨x,i,y,(mem_erase.mp j).2,xy.ne,?_⟩
      intro z k w a b ne
      by_cases r : w ∈ P
      · exact q.1 k (mem_erase.mp r).2 ne
      exact (miss ⟨w,mem_sdiff.mpr ⟨in_live a xy b.symm,r⟩,b⟩).elim
    have fail : ¬ MissedIndependent G x y :=
      fun sep => none ⟨y,(mem_erase.mp j).2,xy.ne,sep⟩
    unfold MissedIndependent at fail
    push Not at fail
    obtain ⟨a,b,xa,xb,ma,mb,ab⟩ := fail
    have outside {u v} (p : G.Adj x u) (r : G.Adj x v) (e : G.Adj u v)
        (mu : ¬ G.Adj y u) (mv : ¬ G.Adj y v) : u ∈ D.erase w := by
      refine mem_erase.mpr ⟨fun eq => mu (eq.symm ▸ yw),mem_sdiff.mpr ⟨in_live p r e,?_⟩⟩
      intro uP
      exact mu (pair j uP (fun eq => mv (eq.symm ▸ e)))
    have aj := outside xa xb ab ma mb
    have bj := outside xb xa ab.symm mb ma
    have two := one_lt_card.mpr ⟨a,aj,b,bj,ab.ne⟩
    rw [card_erase_of_mem m] at two
    exact ⟨w,m,yw,by omega,remaining_edge small m aj bj ab⟩
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp size
  have ma : a ∈ P := by rw [eq]; simp
  have mb : b ∈ P := by rw [eq]; simp
  have mc : c ∈ P := by rw [eq]; simp
  obtain ⟨u,du,au,three,cu⟩ := pick a ma
  obtain ⟨v,dv,bv,_,cv⟩ := pick b mb
  obtain ⟨w,dw,cw,_,cw'⟩ := pick c mc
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
