import MathProofs.Erdos151.Links

/-! Properties of an edge-minimal noncolorable subgraph on the host vertices. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F A B : SimpleGraph V} {R : Finset V} {x y : V}

theorem Core.smaller (core : Core G F) {D : SimpleGraph V} (sub : D ≤ F)
    (e : F.Adj x y) (gone : ¬ D.Adj x y) : ColorableOn D univ :=
  Classical.byContradiction fun bad => gone (core.2.2 bad sub e)

theorem Core.edge (core : Core G F) : ∃ u v, F.Adj u v := by
  by_contra h
  have free : TriangleFreeOn F univ := fun _ _ _ _ _ _ e => (h ⟨_,_,e⟩).elim
  exact core.2.1 ⟨F,F,le_rfl,le_rfl,free,free,fun _ _ _ _ e => Or.inl e,
    fun _ _ _ _ e => (h ⟨_,_,e⟩).elim⟩

/-- Restrict edges while keeping the vertex type, so isolated vertices do not
change the cardinalities in the ambient problem. -/
def inside (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ R ∧ v ∈ R
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

omit [Fintype V] in
theorem inside_le : inside G R ≤ G := fun _ _ e => e.1

theorem core_on (bad : ¬ ColorableOn G R) :
    ∃ F, Core G F ∧ ∀ ⦃u v⦄, F.Adj u v → u ∈ R := by
  have bad' : ¬ ColorableOn (inside G R) univ := by
    rintro ⟨X,Y,h⟩
    exact bad ⟨X,Y,h.red.trans inside_le,h.blue.trans inside_le,
      fun _ _ _ _ _ _ => h.redFree (mem_univ _) (mem_univ _) (mem_univ _),
      fun _ _ _ _ _ _ => h.blueFree (mem_univ _) (mem_univ _) (mem_univ _),
      fun _ _ hu hv e => h.cover (mem_univ _) (mem_univ _) ⟨e,hu,hv⟩,
      fun _ _ _ _ => h.disjoint (mem_univ _) (mem_univ _)⟩
  obtain ⟨Q,sub,minQ⟩ := select_core _ bad'
  exact ⟨Q,⟨sub.trans inside_le,minQ⟩,fun _ _ e => (sub e).2.1⟩

/-- Add the spokes of one color to a coloring away from x. -/
def spokes (F A : SimpleGraph V) (x : V) (I : Finset V) : SimpleGraph V where
  Adj u v := A.Adj u v ∨ F.Adj u v ∧ (u = x ∧ v ∈ I ∨ v = x ∧ u ∈ I)
  symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm (fun h => ⟨h.1.symm,Or.symm h.2⟩)⟩
  loopless := ⟨fun _ e => e.elim (fun a => a.ne rfl) (fun s => s.1.ne rfl)⟩

omit [Fintype V] in
theorem spokes_le (sub : A ≤ F) {I : Finset V} : spokes F A x I ≤ F :=
  fun _ _ e => e.elim (fun a => sub a) And.left

theorem spokes_at (off : A ≤ inside F (univ.erase x)) {I : Finset V}
    (e : (spokes F A x I).Adj x y) : F.Adj x y ∧ y ∈ I := by
  rcases e with a | ⟨f,h⟩
  · exact False.elim ((notMem_erase _ _) (off a).2.1)
  · exact ⟨f,h.elim And.right (fun z => (f.ne z.1.symm).elim)⟩

omit [Fintype V] in
theorem spokes_away {u v : V} {I : Finset V} (hu : u ≠ x) (hv : v ≠ x)
    (e : (spokes F A x I).Adj u v) : A.Adj u v :=
  e.resolve_right fun h => h.2.elim (fun z => hu z.1) (fun z => hv z.1)

theorem spokes_free {I : Finset V} (sub : A ≤ inside F (univ.erase x))
    (t : TriangleFreeOn A univ) (i : Independent A I) :
    TriangleFreeOn (spokes F A x I) univ := by
  let C := spokes F A x I
  have atX {v w : V} (xv : C.Adj x v) (xw : C.Adj x w) (vw : C.Adj v w) : False :=
    i (spokes_at sub xv).2 (spokes_at sub xw).2 (spokes_away xv.ne.symm xw.ne.symm vw)
  intro u v w hu hv hw uv uw vw
  by_cases ux : u = x
  · subst u; exact atX uv uw vw
  by_cases vx : v = x
  · subst v; exact atX uv.symm vw uw
  by_cases wx : w = x
  · subst w; exact atX uw.symm vw.symm uv
  exact t hu hv hw (spokes_away ux vx uv) (spokes_away ux wx uw) (spokes_away vx wx vw)

/-- Extending any coloring across the omitted star contradicts minimality. -/
theorem Core.no_split (core : Core G F) {X Y : SimpleGraph V}
    (h : GoodOn (inside F (univ.erase x)) univ X Y)
    {I : Finset V} (i : Independent X I) (j : Independent Y (neighborsIn F univ x \ I)) :
    False := by
  let N := neighborsIn F univ x
  have sx := h.red.trans inside_le
  have sy := h.blue.trans inside_le
  let U := spokes F X x I
  let W := spokes F Y x (N \ I)
  have paint {v : V} (f : F.Adj x v) : U.Adj x v ∨ W.Adj x v := by
    by_cases m : v ∈ I
    · exact Or.inl (Or.inr ⟨f,Or.inl ⟨rfl,m⟩⟩)
    · exact Or.inr (Or.inr ⟨f,Or.inl ⟨rfl,mem_sdiff.mpr
        ⟨mem_neighbors.mpr ⟨mem_univ _,f⟩,m⟩⟩⟩)
  have unique {v : V} (p : U.Adj x v) (q : W.Adj x v) : False :=
    (mem_sdiff.mp (spokes_at h.blue q).2).2 (spokes_at h.red p).2
  apply core.2.1
  refine ⟨U,W,spokes_le sx,spokes_le sy,spokes_free h.red h.redFree i,
    spokes_free h.blue h.blueFree j,?_,?_⟩
  · intro u v hu hv f
    by_cases ux : u = x
    · subst u; exact paint f
    by_cases vx : v = x
    · subst v; exact (paint f.symm).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
    exact (h.cover hu hv ⟨f,mem_erase.mpr ⟨ux,hu⟩,mem_erase.mpr ⟨vx,hv⟩⟩).imp
      Or.inl Or.inl
  · intro u v hu hv p q
    by_cases ux : u = x
    · subst u; exact unique p q
    by_cases vx : v = x
    · subst v; exact unique p.symm q.symm
    exact h.disjoint hu hv (spokes_away ux vx p) (spokes_away ux vx q)


/-- The small-link extension bound, using a direct partition proof. -/
theorem Core.degree_eight (core : Core G F) (hk : G.CliqueFree 4) (e : F.Adj x y) :
    8 ≤ (neighborsIn F univ x).card := by
  by_contra! lt
  let N := neighborsIn F univ x
  obtain ⟨X,Y,h⟩ := core.smaller (inside_le (R := univ.erase x)) e
    (fun q => notMem_erase _ _ q.2.1)
  have tf : TriangleFreeOn F N := by
    have sub : N ⊆ neighborsIn G univ x := fun _ hu =>
      mem_neighbors.mpr ⟨mem_univ _, core.1 (mem_neighbors.mp hu).2⟩
    intro u v w hu hv hw uv uw vw
    exact (neighborhood_free G hk univ x).1 (sub hu) (sub hv) (sub hw)
      (core.1 uv) (core.1 uw) (core.1 vw)
  have sx := h.red.trans inside_le
  have sy := h.blue.trans inside_le
  obtain ⟨I,i,j⟩ := link_split (by change (neighborsIn F univ x).card ≤ 7; omega) tf sx sy
    (fun _ _ => h.disjoint (mem_univ _) (mem_univ _))
  exact core.no_split h i j

def withoutPair (F : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := F.Adj u v ∧ ¬ (u = x ∧ v = y ∨ u = y ∧ v = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun p => h.2 (p.elim
    (fun z => Or.inr z.symm) (fun z => Or.inl z.symm))⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

omit [Fintype V] in
theorem withoutPair_le : withoutPair F x y ≤ F := fun _ _ e => e.1

/-- Either choice of color for the omitted edge must close a triangle. -/
theorem Core.witness (core : Core G F) (e : F.Adj x y)
    (h : GoodOn (withoutPair F x y) univ A B) :
    ∃ z, A.Adj x z ∧ A.Adj y z := by
  by_contra none
  let C := spokes F A x {y}
  have base {u v : V} (p : C.Adj u v) :
      A.Adj u v ∨ (u = x ∧ v = y ∨ u = y ∧ v = x) := by
    rcases p with a | ⟨_,p⟩
    · exact Or.inl a
    · exact Or.inr (p.elim (fun z => Or.inl ⟨z.1,mem_singleton.mp z.2⟩)
        (fun z => Or.inr ⟨mem_singleton.mp z.2,z.1⟩))
  have blocked {z : V} (p : C.Adj x z) (q : C.Adj y z) : False := by
    apply none
    exact ⟨z,(base p).resolve_right (fun m => m.elim
      (fun a => q.ne a.2.symm) (fun a => e.ne a.1)),
      (base q).resolve_right (fun m => m.elim (fun a => e.ne a.1.symm)
        (fun a => p.ne a.2.symm))⟩
  have old {u v w : V} (uv : C.Adj u v) (uw : C.Adj u w) (vw : C.Adj v w) :
      A.Adj u v := by
    apply (base uv).resolve_right
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact blocked uw vw
    · exact blocked vw uw
  apply core.2.1
  refine ⟨C,B,spokes_le (h.red.trans withoutPair_le), h.blue.trans withoutPair_le,
    ?_,h.blueFree,?_,?_⟩
  · intro u v w hu hv hw uv uw vw
    exact h.redFree hu hv hw (old uv uw vw) (old uw uv vw.symm) (old vw uv.symm uw.symm)
  · intro u v hu hv f
    by_cases same : u = x ∧ v = y ∨ u = y ∧ v = x
    · rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inr ⟨f,Or.inl ⟨rfl,mem_singleton_self _⟩⟩)
      · exact Or.inl (Or.inr ⟨f,Or.inr ⟨rfl,mem_singleton_self _⟩⟩)
    exact (h.cover hu hv ⟨f,same⟩).imp Or.inl id
  · intro u v hu hv p q
    exact h.disjoint hu hv ((base p).resolve_right (h.blue q).2) q

theorem Core.codegree_two (core : Core G F) (e : F.Adj x y) : 2 ≤ codegree F x y := by
  obtain ⟨X,Y,h⟩ := core.smaller (withoutPair_le (x := x) (y := y)) e
    (fun q => q.2 (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨r,xr,yr⟩ := core.witness e h
  obtain ⟨s,xs,ys⟩ := core.witness e h.flip
  exact one_lt_card.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(h.red xr).1,(h.red yr).1⟩,
    s,mem_filter.mpr ⟨mem_univ _,(h.blue xs).1,(h.blue ys).1⟩,
    fun eq => h.disjoint (mem_univ _) (mem_univ _) xr (eq.symm ▸ xs)⟩

theorem Core.not_lone (core : Core G F) (e : F.Adj x y) : ¬ Lone G x y := by
  have pos : 0 < codegree F x y := lt_of_lt_of_le (by decide) (core.codegree_two e)
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨xz,yz⟩ := (mem_filter.mp hz).2
  exact fun h => h.2 ⟨z,core.1 xz,core.1 yz⟩

theorem Core.lone_bound (core : Core G F) (hk : G.CliqueFree 4)
    (e : F.Adj x y) {U : Finset V} (sub : R ⊆ U)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ U) :
    (R.filter (Lone G x)).card + 8 ≤ (neighborsIn G U x).card := by
  have d : Disjoint (R.filter (Lone G x)) (neighborsIn F univ x) :=
    disjoint_left.mpr fun _ a b => core.not_lone (mem_neighbors.mp b).2 (mem_filter.mp a).2
  have inc : R.filter (Lone G x) ∪ neighborsIn F univ x ⊆ neighborsIn G U x := by
    intro z hz
    apply mem_neighbors.mpr
    rcases mem_union.mp hz with m | m
    · exact ⟨sub (mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
    · have f := (mem_neighbors.mp m).2
      exact ⟨supp f.symm,core.1 f⟩
  have h := card_le_card inc
  rw [card_union_of_disjoint d] at h
  exact le_trans (Nat.add_le_add_left (core.degree_eight hk e) _) h

end Erdos151
