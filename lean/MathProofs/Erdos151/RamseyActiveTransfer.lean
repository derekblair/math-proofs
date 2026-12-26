import MathProofs.Erdos151.RamseyActiveResidual

/-! Reuse the short pair and star. In the pair case a further anchor
either leaves 42 vertices or leaves 41 with a cheaper next anchor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts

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

variable [Fintype V]

theorem ten41 (p : Inputs V) (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 41) (m : x ∈ R) (e : F.Adj x y)
    (d : (neighborsIn G R x).card ≤ 7) : FreeIn G R 10 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    have := lower_sum (k := 8) c bad p.nine36 m
    have := lone_four core hk bd e R
    have := active_degree core hk bd e R
    have choose : ∃ J ⊆ neighborsIn F R x, Independent G J ∧ 0 < J.card ∧
        J.card ≤ 2 ∧ (neighborsIn G R x).card ≤ 5 + J.card := by
      by_cases low : (neighborsIn G R x).card ≤ 6
      · obtain ⟨v,u⟩ := card_pos.mp (show 0 < (neighborsIn F R x).card by omega)
        exact ⟨{v},singleton_subset_iff.mpr u,one_independent G v,by simp,by simp,
          by rw [card_singleton]; omega⟩
      obtain ⟨J,j,t,i⟩ := pair_of_three (link core.1 hk R x) (by omega)
      exact ⟨J,j,i,by omega,by omega,by omega⟩
    obtain ⟨J,j,i,pos,small,cost⟩ := choose
    obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 35) core m j i (by omega) (by omega)
    exact bad (free_anchor m s l (nine35 p core hk bd size (retained j keep pos)))
  exact ten_of_uncolored hk (by omega) col

theorem eleven49 (p : Inputs V) (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : 49 ≤ R.card) (m : x ∈ R) (e : F.Adj x y)
    (d : (neighborsIn G R x).card ≤ 9) : FreeIn G R 11 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    have := lower_sum (k := 9) c bad p.ten43 m
    have := lone_four core hk bd e R
    have := active_degree core hk bd e R
    have tf := link core.1 hk R x
    have step (I) (i : I ⊆ neighborsIn F R x) (f : Independent G I)
        (pos : 0 < I.card) (small : I.card ≤ 3) (save : (neighborsIn G R x).card ≤ 6 + I.card) :
        False := by
      obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 42) core m i f (by omega) (by omega)
      exact bad (free_anchor m s l (ten42 p core hk bd size (retained i keep pos)))
    obtain ⟨J,j,t,i⟩ := pair_of_three tf (by omega)
    by_cases low : (neighborsIn G R x).card ≤ 8
    · exact step J j i (by omega) (by omega) (by omega)
    by_cases triple : ∃ I ⊆ neighborsIn F R x, I.card = 3 ∧ Independent G I
    · obtain ⟨I,a,b,f⟩ := triple
      exact step I a f (by omega) (by omega) (by omega)
    obtain ⟨v,u⟩ := card_pos.mp (show 0 < J.card by omega)
    have two := link_two tf (by omega) triple (j u)
    have edge := (mem_neighbors.mp (j u)).2
    obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 41) core m j i (by omega) (by omega)
    have := lost_neighbors core.1 m s l (keep u) edge
    have := degree_cap (k := 10) hk bad v
    exact bad (free_anchor m s l (ten41 p core hk bd size (keep u) edge.symm (by omega)))
  exact eleven_of_uncolored hk bd (by omega) col

theorem finish (p : Inputs V) (hk : G.CliqueFree 4) (bd : Bounded G) (core : Core G F)
    (n : 64 ≤ Fintype.card V) : HasFree G 13 := by
  cases cut_plan core hk bd with
  | pair u v w R e l m f _ size =>
    have d := protected_degree core bd (mem_insert_self _ _) l m f
    obtain ⟨I,i,t,j⟩ := eleven49 p core hk bd (by omega) m f d
    obtain ⟨ok,sz⟩ := glue G l i j
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star A R a l keep size =>
    obtain ⟨v,_,w,m,f⟩ := keep
    obtain ⟨S,q,s,r⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m)
      (by simp : ({w} : Finset V).card ≤ 42) (by omega)
    have live : ActiveIn F S := ⟨w,singleton_subset_iff.mp q,v,f.symm⟩
    obtain ⟨I,i,t,j⟩ := ten42 p core hk bd r live
    obtain ⟨ok,sz⟩ := glue G l (i.trans s) j
    exact ⟨A ∪ I,by omega,ok⟩

end ActiveCuts

/-- Conditional at order 64. The finite hypotheses concern only orders
23 and 25 through 29, with independence caps six and seven. -/
theorem bound_from_active {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 64 ≤ Fintype.card V) (h : H13 V) (p : ActiveCuts.Inputs V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core => ActiveCuts.finish p hk bd core n

end Erdos151
