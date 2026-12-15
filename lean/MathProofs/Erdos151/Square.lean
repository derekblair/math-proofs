import MathProofs.Erdos151.Small

/-! A square in a small cubic link gives one extra lost neighbor on
a protected 47-set. No isomorphism classification of links is used. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {p u v x w : V}

theorem link_degree (F : SimpleGraph V) (p u : V) :
    (neighborsIn F (neighborsIn F univ p) u).card = codegree F p u := by
  unfold codegree
  congr 1
  ext z
  simp [mem_neighbors]

theorem square_at (core : Core G F) (hk : G.CliqueFree 4) (e : F.Adj p u)
    (small : (neighborsIn F univ p).card ≤ 9)
    (cubic : ∀ ⦃x y⦄, F.Adj x y → codegree F x y = 3) :
    ∃ x v w, F.Adj p x ∧ F.Adj p v ∧ x ≠ v ∧ w ≠ u ∧ F.Adj u x ∧ F.Adj u v ∧
      F.Adj x w ∧ F.Adj v w ∧ ¬ G.Adj x v ∧ ¬ G.Adj u w := by
  let L := neighborsIn F univ p
  let K := neighborsIn F L u
  let D := fun a => (neighborsIn F L a).erase u
  have sz : K.card = 3 := (link_degree F p u).trans (cubic e)
  have link {z : V} (a : z ∈ L) : z ∈ neighborsIn G univ p :=
    mem_neighbors.mpr ⟨mem_univ _,core.1 (mem_neighbors.mp a).2⟩
  have um : u ∈ L := mem_neighbors.mpr ⟨mem_univ _,e⟩
  have nonedge {a b c : V} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
      (ab : F.Adj a b) (ac : F.Adj a c) : ¬ G.Adj b c :=
    (neighborhood_free G hk univ p).1 (link ha) (link hb) (link hc)
      (core.1 ab) (core.1 ac)
  have n (a : V) (ha : a ∈ K) : (D a).card = 2 := by
    obtain ⟨al,ua⟩ := mem_neighbors.mp ha
    unfold D L
    rw [card_erase_of_mem (mem_neighbors.mpr ⟨um,ua.symm⟩),link_degree,
      cubic (mem_neighbors.mp al).2]
  have nu : u ∉ K := fun h => (mem_neighbors.mp h).2.ne rfl
  have ku : insert u K ⊆ L := insert_subset um (filter_subset _ _)
  have room : (L \ insert u K).card ≤ 5 := by
    rw [card_sdiff_of_subset ku,card_insert_of_notMem nu,sz]
    change L.card ≤ 9 at small
    omega
  have inc : K.biUnion D ⊆ L \ insert u K := by
    intro z hz
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp hz
    obtain ⟨ne,hm⟩ := mem_erase.mp m
    obtain ⟨al,ua⟩ := mem_neighbors.mp ha
    obtain ⟨zl,az⟩ := mem_neighbors.mp hm
    refine mem_sdiff.mpr ⟨zl,fun h => ?_⟩
    have k := (mem_insert.mp h).resolve_left ne
    exact nonedge al um zl ua.symm az (core.1 (mem_neighbors.mp k).2)
  by_contra bad
  have dis : (↑K : Set V).PairwiseDisjoint D := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨al,ua⟩ := mem_neighbors.mp ha
    obtain ⟨bl,ub⟩ := mem_neighbors.mp hb
    obtain ⟨zl,az⟩ := mem_neighbors.mp (mem_erase.mp za).2
    have bz := (mem_neighbors.mp (mem_erase.mp zb).2).2
    exact bad ⟨a,b,z,(mem_neighbors.mp al).2,(mem_neighbors.mp bl).2,ne,(mem_erase.mp za).1,ua,ub,az,bz,
      nonedge um al bl ua ub,nonedge al um zl ua.symm az⟩
  have h := (card_le_card inc).trans room
  rw [card_biUnion dis,sum_congr rfl n,sum_const,sz] at h
  norm_num at h

theorem pool_four (core : Core G F) (hk : G.CliqueFree 4) (e : F.Adj u v)
    (d : codegree G u v = 3) : 4 ≤ (pool G F univ u v).card := by
  let N := neighborsIn F univ u
  let Y := neighborsIn G univ v
  have sub : N ⊆ neighborsIn G univ u := fun _ h =>
    mem_neighbors.mpr ⟨mem_univ _,core.1 (mem_neighbors.mp h).2⟩
  have upper : (N ∩ Y).card ≤ 3 := by
    rw [← d,common_count]
    exact card_le_card (inter_subset_inter_right sub)
  have sz : 8 ≤ N.card := core.degree_eight hk e
  have sum := card_sdiff_add_card_inter N Y
  have m : v ∈ N \ Y := mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,e⟩,
    fun h => (mem_neighbors.mp h).2.ne rfl⟩
  change 4 ≤ ((N \ Y).erase v).card
  rw [card_erase_of_mem m]
  omega

theorem keep_square_vertex (core : Core G F) (hk : G.CliqueFree 4)
    (pu : F.Adj p u) (px : F.Adj p x) (pv : F.Adj p v)
    (ux : F.Adj u x) (uv : F.Adj u v) (xv : ¬ G.Adj x v)
    (d : codegree G u v = 3) (dx : codegree G u x = 3) (ne : x ≠ v) :
    ∃ J ⊆ pool G F univ u v, J.card = 2 ∧ Independent G J ∧ x ∈ J := by
  let P := pool G F univ u v
  let C := neighborsIn G univ u ∩ neighborsIn G univ x
  have cp : p ∈ C := mem_inter.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,core.1 pu.symm⟩,
    mem_neighbors.mpr ⟨mem_univ _,core.1 px.symm⟩⟩
  have np : p ∉ P := fun h => (mem_sdiff.mp (mem_erase.mp h).2).2
    (mem_neighbors.mpr ⟨mem_univ _,core.1 pv.symm⟩)
  have xp : x ∈ P := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_neighbors.mpr
    ⟨mem_univ _,ux⟩,fun h => xv (mem_neighbors.mp h).2.symm⟩⟩
  have small : (C.erase p).card = 2 := by
    rw [card_erase_of_mem cp,show C.card = 3 from (common_count G u x).symm.trans dx]
  have big : 4 ≤ P.card := pool_four core hk uv d
  obtain ⟨a,ha,no⟩ := exists_mem_notMem_of_card_lt_card
    (show (C.erase p).card < (P.erase x).card by rw [card_erase_of_mem xp]; omega)
  obtain ⟨ax,ap⟩ := mem_erase.mp ha
  have ua := (pool_sub core (Subset.refl _) ap)
  have noax : ¬ G.Adj a x := fun f => no (mem_erase.mpr
    ⟨fun eq => np (eq ▸ ap),mem_inter.mpr ⟨ua,mem_neighbors.mpr ⟨mem_univ _,f.symm⟩⟩⟩)
  refine ⟨{a,x},insert_subset ap (singleton_subset_iff.mpr xp),
    card_pair_eq_two_iff.mpr ax,?_,by simp⟩
  intro i j hi hj f
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact f.ne rfl
  · exact noax f
  · exact noax f.symm
  · exact f.ne rfl


theorem drop_five (core : Core G F) (bounded : Bounded G)
    (ux : F.Adj u x) (xw : F.Adj x w) (ne : w ≠ u) (uw : ¬ G.Adj u w)
    (dx : codegree G u x = 3) {S : Finset V} (l : Legal G {u,v} S)
    (keep : x ∈ S) (drop : w ∉ S) : (neighborsIn G S x).card ≤ 7 := by
  let C := neighborsIn G univ u ∩ neighborsIn G univ x
  have sz : C.card = 3 := (common_count G u x).symm.trans dx
  have out : u ∉ S := fun h => disjoint_left.mp l.1 (mem_insert_self _ _) h
  have dis : Disjoint {w,u} C := by
    apply disjoint_left.mpr
    intro z hz m
    have uz := (mem_neighbors.mp (mem_inter.mp m).1).2
    rcases mem_insert.mp hz with rfl | h
    · exact uw uz
    · exact uz.ne (mem_singleton.mp h).symm
  have lost : Disjoint ({w,u} ∪ C) (neighborsIn G S x) := by
    apply disjoint_left.mpr
    intro z hz m
    obtain ⟨zs,xz⟩ := mem_neighbors.mp m
    rcases mem_union.mp hz with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact drop zs
      · exact out (mem_singleton.mp h ▸ zs)
    · exact (l.2 u (mem_insert_self _ _)).2
        (mem_neighbors.mpr ⟨mem_union.mpr (.inr keep),core.1 ux⟩)
        (mem_neighbors.mpr ⟨mem_union.mpr (.inr zs),(mem_neighbors.mp
          (mem_inter.mp h).1).2⟩) xz
  have sub : ({w,u} ∪ C) ∪ neighborsIn G S x ⊆ neighborsIn G univ x :=
    union_subset (union_subset (insert_subset (mem_neighbors.mpr ⟨mem_univ _,core.1 xw⟩)
      (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨mem_univ _,core.1 ux.symm⟩)))
      inter_subset_right) (filter_subset_filter _ (subset_univ _))
  have n := (card_le_card sub).trans (bounded x)
  rw [card_union_of_disjoint lost,card_union_of_disjoint dis,card_pair_eq_two_iff.mpr ne,sz] at n
  omega

/-- A 47-vertex residual is enough if an extra neighbor is deleted.
Put two adjacent vertices of a link square at the anchors, keep a third
and deliberately discard the fourth. -/
theorem square_residual (hk : G.CliqueFree 4) (core : Core G F) (bounded : Bounded G)
    (n : Fintype.card V = 64) (no : ¬ ShortPlan G F) :
    ∃ u v x : V, ∃ R : Finset V, u ≠ v ∧ Legal G {u,v} R ∧ R.card = 47 ∧
      x ∈ R ∧ F.Adj u x ∧ (neighborsIn G R x).card ≤ 7 := by
  have cap {a b : V} (f : F.Adj a b) : codegree G a b ≤ 3 :=
    (remaining_codegrees core hk bounded (by omega) no f).2.2.2.1 n
  have cubic : ∀ ⦃a b⦄, F.Adj a b → codegree F a b = 3 :=
    fun _ _ f => cubic_of_cap core
      (fun i j g => (core.host_codegree i j).trans (cap g)) f
  have exactG {a b : V} (f : F.Adj a b) : codegree G a b = 3 :=
    le_antisymm (cap f) ((cubic f).ge.trans (core.host_codegree a b))
  obtain ⟨p,u,pu⟩ := core.edge
  have d := exactG pu
  have sp := small_degree core hk bounded no pu (by omega)
  obtain ⟨x,v,w,px,pv,xv,wu,ux,uv,xw,vw,non,uw⟩ :=
    square_at core hk pu (by omega) cubic
  obtain ⟨J,j,jn,ij,hx⟩ :=
    keep_square_vertex core hk pu px pv ux uv non (exactG uv) (exactG ux) xv
  let P := pool G F univ v u
  have pw : w ∈ P := mem_erase.mpr ⟨wu,mem_sdiff.mpr
    ⟨mem_neighbors.mpr ⟨mem_univ _,vw⟩,fun m => uw (mem_neighbors.mp m).2⟩⟩
  have big : 3 ≤ (P.erase w).card := by
    have b : 4 ≤ P.card := pool_four core hk uv.symm (exactG uv.symm)
    rw [card_erase_of_mem pw]
    omega
  have sub : P.erase w ⊆ neighborsIn G univ v := pool_sub core (erase_subset _ _)
  have tf : TriangleFreeOn G (P.erase w) := fun _ _ _ a b c =>
    (neighborhood_free G hk univ v).1 (sub a) (sub b) (sub c)
  obtain ⟨K,k,kn,ik⟩ := pair_of_three tf big
  obtain ⟨S,_,l,sz,js,avoid⟩ := pair_details core (fun _ _ _ => mem_univ _) uv j
    (k.trans (erase_subset _ _)) ij ik
  have drop : w ∉ S := fun h => (mem_erase.mp (k (avoid w h (core.1 vw)))).1 rfl
  have dx := drop_five core bounded ux xw wu uw (exactG ux) l (js hx) drop
  have du := bounded u
  have dv := bounded v
  rw [card_univ,← common_count,exactG uv] at sz
  obtain ⟨R,keep,s,r⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (js hx)) (by simp : ({x} : Finset V).card ≤ 47)
    (by omega)
  exact ⟨u,v,x,R,uv.ne,l.trim s,r,singleton_subset_iff.mp keep,ux,
    (card_le_card (filter_subset_filter _ s)).trans dx⟩

theorem square_free (hk : G.CliqueFree 4) (core : Core G F) (bounded : Bounded G)
    (r28 : ∀ U : Finset V, RamseyOn U 28 8) (r41 : ∀ U : Finset V, RamseyOn U 41 10)
    (n : Fintype.card V = 64) (no : ¬ ShortPlan G F) : HasFree G 13 := by
  obtain ⟨u,v,x,R,ne,l,r,hx,e,d⟩ := square_residual hk core bounded n no
  have eleven : FreeIn G R 11 := by
    by_cases c : ColorableOn G R
    · have lone := core.lone_bound hk e.symm (subset_univ R) (fun _ _ _ => mem_univ _)
      have cap := bounded x
      obtain ⟨T,t,size,f⟩ := protected_residual (d := 6) r (r41 R) c hx (by omega)
      exact ⟨T,t,size.ge,f⟩
    · exact uncolored_eleven hk r28 r.ge c
  obtain ⟨T,_,sz,f⟩ := free_two (mem_univ _) (mem_univ _) ne (subset_univ R) l eleven
  exact ⟨T,sz,f⟩

end Erdos151
