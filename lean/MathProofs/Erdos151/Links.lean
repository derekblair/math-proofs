import MathProofs.Erdos151.Reduction

/-!
A triangle-free link on at most seven vertices admits a bipartition with
at most one internal edge. We prove the version needed to extend a coloring
by a star. No graph enumeration or small Ramsey table is required.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151
variable {V : Type*} {G A B : SimpleGraph V} {R S : Finset V}

theorem Independent.subset (h : Independent G R) (s : S ⊆ R) : Independent G S :=
  fun _ _ hx hy => h (s hx) (s hy)

theorem Independent.insert_of (h : Independent G R) {b : V}
    (out : ∀ x ∈ R, ¬ G.Adj b x) : Independent G (insert b R) := by
  intro x y hx hy e
  rcases mem_insert.mp hx with rfl | hx1
  · rcases mem_insert.mp hy with rfl | hy1
    · exact e.ne rfl
    · exact out y hy1 e
  rcases mem_insert.mp hy with rfl | hy1
  · exact out x hx1 e.symm
  · exact h hx1 hy1 e

theorem Independent.subgraph (h : Independent G R) (a : A ≤ G) :
    Independent A R := fun _ _ hx hy e => h hx hy (a e)

theorem neighbors_independent (t : TriangleFreeOn G R) {v : V} (hv : v ∈ R) :
    Independent G (neighborsIn G R v) := by
  intro x y hx hy
  exact t hv (mem_filter.mp hx).1 (mem_filter.mp hy).1
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem mem_neighbors {v x : V} :
    x ∈ neighborsIn G R v ↔ x ∈ R ∧ G.Adj v x := mem_filter

theorem deg_at_least_two {v x y : V} (hx : x ∈ neighborsIn G R v)
    (hy : y ∈ neighborsIn G R v) (ne : x ≠ y) :
    2 ≤ (neighborsIn G R v).card :=
  one_lt_card.mpr ⟨x,hx,y,hy,ne⟩

theorem triple_card {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ({x,y,z} : Finset V).card = 3 := by simp [xy,xz,yz]

theorem triple_in {x y z : V} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : 3 ≤ R.card := by
  rw [← triple_card xy xz yz]
  exact card_le_card (by simp [insert_subset_iff,singleton_subset_iff,hx,hy,hz])

/-- Enlarge the neighborhood of a maximum-degree vertex v to an independent
set I, excluding v. If |I| ≤ 2, vertices outside I and v must map injectively
to I along edges, since every vertex of I already sees v if the maximum degree is two. -/
theorem link_partition [Fintype V] (size : R.card ≤ 7) (t : TriangleFreeOn G R)
    (ne : R.Nonempty) :
    ∃ v ∈ R, ∃ I ⊆ R.erase v, Independent G I ∧ neighborsIn G R v ⊆ I ∧
      ((R.erase v) \ I).card ≤ 3 ∧
      (((R.erase v) \ I).card = 3 → ∀ x ∈ R, (neighborsIn G R x).card ≤ 3) := by
  obtain ⟨v,hv,maxv⟩ := exists_max_image R (fun x => (neighborsIn G R x).card) ne
  let N := neighborsIn G R v
  have hsub : N ⊆ R.erase v := fun _ hx =>
    mem_erase.mpr ⟨(mem_neighbors.mp hx).2.ne.symm,(mem_neighbors.mp hx).1⟩
  obtain ⟨I,ni,im⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun X : Finset V => X ⊆ R.erase v ∧ Independent G X) N
    ⟨hsub,neighbors_independent t hv⟩
  obtain ⟨isub,ind⟩ := im.1
  let T := R.erase v \ I
  have count : T.card = R.card - 1 - I.card := by
    rw [show T = R.erase v \ I from rfl, card_sdiff_of_subset isub,card_erase_of_mem hv]
  have bound (x : V) (hx : x ∈ R) : (neighborsIn G R x).card ≤ I.card :=
    (maxv x hx).trans (card_le_card ni)
  refine ⟨v,hv,I,isub,ind,ni,?_,?_⟩
  · change T.card ≤ 3
    by_contra! big
    have small : I.card ≤ 2 := by omega
    -- For each x outside I, maximality forces a neighbor in I.
    have hit (x : T) : ∃ a : I, G.Adj a x := by
      by_contra h
      have ext : Independent G (insert x.val I) :=
        ind.insert_of fun a ha ax => h ⟨⟨a,ha⟩,ax.symm⟩
      have sub := im.2 ⟨insert_subset (mem_sdiff.mp x.property).1 isub, ext⟩
        (subset_insert _ _)
      exact (mem_sdiff.mp x.property).2 (sub (mem_insert_self _ _))
    choose f edge using hit
    have inj : Function.Injective f := by
      intro x y eq
      by_contra neq
      have X := mem_erase.mp (mem_sdiff.mp x.property).1
      have Y := mem_erase.mp (mem_sdiff.mp y.property).1
      have ax := edge x
      have ay := edge y
      rw [← eq] at ay
      have aR := (mem_erase.mp (isub (f x).property)).2
      have hi := deg_at_least_two (mem_neighbors.mpr ⟨X.2,ax⟩)
        (mem_neighbors.mpr ⟨Y.2,ay⟩) (fun h => neq (Subtype.ext h))
      have hmax := maxv (f x) aR
      change (neighborsIn G R (f x)).card ≤ N.card at hmax
      have full : N = I := eq_of_subset_of_card_le ni (by omega)
      have ha : (f x).val ∈ N := by rw [full]; exact (f x).property
      have av := (mem_neighbors.mp ha).2.symm
      have three := triple_in (mem_neighbors.mpr ⟨X.2,ax⟩) (mem_neighbors.mpr ⟨Y.2,ay⟩)
        (mem_neighbors.mpr ⟨hv,av⟩) (fun h => neq (Subtype.ext h)) X.1 Y.1
      have nsmall := card_le_card ni
      omega
    have := card_le_card_of_injective inj
    omega
  · change T.card = 3 → _
    intro ht x hx
    exact (bound x hx).trans (by omega)

/-- An edge coloring on a triangle-free link admits compatible colors
on all spokes whenever the link has at most seven vertices. -/
theorem link_split [Fintype V] (size : R.card ≤ 7) (t : TriangleFreeOn G R)
    (a : A ≤ G) (b : B ≤ G)
    (dis : ∀ ⦃x y⦄, A.Adj x y → ¬ B.Adj x y) :
    ∃ I : Finset V, Independent A I ∧ Independent B (R \ I) := by
  rcases R.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅,by simp [Independent],by simp [Independent]⟩
  obtain ⟨v,hv,I,isub,ind,ni,sz,bd⟩ := link_partition size t ne
  let T := R.erase v \ I
  have outside {x y : V} (hx : x ∈ R \ I) (hy : y ∈ R \ I) (e : G.Adj x y) :
      x ∈ T := by
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2⟩
    rintro rfl
    exact (mem_sdiff.mp hy).2 (ni (mem_neighbors.mpr ⟨(mem_sdiff.mp hy).1,e⟩))
  have tr : T ⊆ R := sdiff_subset.trans (erase_subset _ _)
  have ti {x : V} (h : x ∈ T) : x ∉ I := (mem_sdiff.mp h).2
  by_contra bad
  have conflict (J : Finset V) (rest : Independent G (R \ J)) :
      ¬ Independent A J ∧ ¬ Independent B J := by
    refine ⟨fun r => bad ⟨J,r,rest.subgraph b⟩,fun bl => bad ⟨R \ J,rest.subgraph a,?_⟩⟩
    exact bl.subset fun x hx => Classical.byContradiction fun nx =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,nx⟩)
  have into {C : SimpleGraph V} {x : V} (c : C ≤ G)
      (h : ¬ Independent C (insert x I)) : ∃ y ∈ I, C.Adj x y := by
    by_contra none
    exact h ((ind.subgraph c).insert_of fun y hy e => none ⟨y,hy,e⟩)
  -- A two-edge path in T lets us move its center to I. Both colors
  -- failing at the center would give four distinct neighbors there.
  have unique {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
      (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
    by_contra yz
    have eq : T = {x,y,z} := (eq_of_subset_of_card_le
      (show ({x,y,z} : Finset V) ⊆ T by simp [insert_subset_iff,singleton_subset_iff,hx,hy,hz])
      (by rw [triple_card xy.ne xz.ne yz]; exact sz)).symm
    have deg := bd (show T.card = 3 by rw [eq,triple_card xy.ne xz.ne yz]) x (tr hx)
    have rest : Independent G (R \ insert x I) := by
      have ends {u w : V} (hu : u ∈ R \ insert x I) (hw : w ∈ R \ insert x I)
          (e : G.Adj u w) : u = y ∨ u = z := by
        have om : R \ insert x I ⊆ R \ I := sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
        have m := outside (om hu) (om hw) e
        rw [eq] at m
        have hne : u ≠ x := fun he => (mem_sdiff.mp hu).2 (mem_insert.mpr (.inl he))
        simpa only [mem_insert, mem_singleton, hne, false_or] using m
      intro u w hu hw e
      have uw := ends hu hw e
      have wu := ends hw hu e.symm
      have no := t (tr hx) (tr hy) (tr hz) xy xz
      rcases uw with rfl | rfl <;> rcases wu with rfl | rfl
      · exact e.ne rfl
      · exact no e
      · exact no e.symm
      · exact e.ne rfl
    obtain ⟨ca,cb⟩ := conflict (insert x I) rest
    obtain ⟨r,hr,red⟩ := into a ca
    obtain ⟨s,hs,blue⟩ := into b cb
    have rs : r ≠ s := by rintro rfl; exact dis red blue
    have ir : I ⊆ R := isub.trans (erase_subset _ _)
    have ry : r ≠ y := fun h => ti hy (h ▸ hr)
    have rz : r ≠ z := fun h => ti hz (h ▸ hr)
    have sy : s ≠ y := fun h => ti hy (h ▸ hs)
    have sz' : s ≠ z := fun h => ti hz (h ▸ hs)
    have sub : ({r,s,y,z} : Finset V) ⊆ neighborsIn G R x := by
      simp [insert_subset_iff,singleton_subset_iff,mem_neighbors,ir hr,ir hs,tr hy,tr hz,a red,b blue,xy,xz]
    have card := card_le_card sub
    simp [rs,ry,rz,sy,sz',yz] at card
    omega
  obtain ⟨noA,noB⟩ := conflict (R \ I) (ind.subset fun x hx =>
    Classical.byContradiction fun nx =>
      (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,nx⟩))
  unfold Independent at noA noB
  push Not at noA noB
  obtain ⟨x,y,hx,hy,red⟩ := noA
  obtain ⟨w,z,hw,hz,blue⟩ := noB
  have tx := outside hx hy (a red)
  have ty := outside hy hx (a red.symm)
  have tw := outside hw hz (b blue)
  have tz := outside hz hw (b blue.symm)
  have separate {i j k l : V} (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
      (e : A.Adj i j) (f : B.Adj k l) : i ≠ k := by
    rintro rfl
    have h := unique hi hj hl (a e) (b f)
    exact dis e (h.symm ▸ f)
  have xw := separate tx ty tz red blue
  have xz := separate tx ty tw red blue.symm
  have yw := separate ty tx tz red.symm blue
  have yz := separate ty tx tw red.symm blue.symm
  have sub : ({x,y,w,z} : Finset V) ⊆ T := by simp [insert_subset_iff,singleton_subset_iff,tx,ty,tw,tz]
  have card := card_le_card sub
  simp [red.ne,blue.ne,xw,xz,yw,yz] at card
  exact (show T.card ≤ 3 from sz).not_gt card

end Erdos151
