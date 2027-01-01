import MathProofs.HasseJump.BagAtomCuts

/-! # A connected set touching every external neighbour

In a smallest such set no vertex can lie on the far side of a
clique cut from an external neighbour outside the cut.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset

variable {P : Poset} {T E D : Finset (Fin P.code.N)} {c : List ℕ}

def Touches (P : Poset) (T E : Finset (Fin P.code.N)) : Prop :=
  ∀ b ∈ E, ∃ a ∈ T, HasseAdj P.code.rel a b

def side (P : Poset) (c : List ℕ) (j : ℕ) (T : Finset (Fin P.code.N)) :=
  T.filter fun x => x.val ∈ c ∨ Slices.label P c x.val = j

theorem side_connected (hc : c ∈ cuts P) (con : ConnectedSet (HasseAdj P.code.rel) T)
    (j : ℕ) : ConnectedSet (HasseAdj P.code.rel) (side P c j T) := by
  let U := side P c j T
  rintro f ⟨a,ha,fa⟩ step b hb
  by_cases all : ∀ x ∈ T, x ∈ U
  · exact con f ⟨a,(mem_filter.mp ha).1,fa⟩
      (fun x mx y my => step x (all x mx) y (all y my)) b (mem_filter.mp hb).1
  have adjacent (x) (mx : x ∈ U) (y) (my : y ∈ T) (e : HasseAdj P.code.rel x y)
      (out : y ∉ U) : x.val ∈ c := by
    by_contra nx
    have ny : y.val ∉ c := fun m => out (mem_filter.mpr ⟨my,.inl m⟩)
    exact out (mem_filter.mpr ⟨my,.inr ((same_label P nx ny e).symm.trans
      ((mem_filter.mp mx).2.resolve_left nx))⟩)
  have hit : ∃ u ∈ U, u.val ∈ c ∧ f u := by
    by_contra no
    refine all fun x mx => (con (fun y => y ∈ U ∧ f y)
      ⟨a,(mem_filter.mp ha).1,ha,fa⟩ ?_ x mx).1
    intro u _ v mv h e
    have m : v ∈ U := by
      by_contra out
      exact no ⟨u,h.1,adjacent u h.1 v mv (e.elim id Or.symm) out,h.2⟩
    exact ⟨m,step u h.1 v m h.2 e⟩
  obtain ⟨u,mu,cu,fu⟩ := hit
  refine con (fun v => v ∈ U → f v) ⟨a,(mem_filter.mp ha).1,fun _ => fa⟩ ?_
    b (mem_filter.mp hb).1 hb
  intro x mx y _ h e my
  by_cases inside : x ∈ U
  · exact step x inside y my (h inside) e
  have cy := adjacent y my x mx (e.elim Or.symm id) inside
  by_cases eq : u = y
  · exact eq ▸ fu
  exact step u mu y my fu (.inl (cut_edge P hc cu cy eq))

theorem side_touches (hc : c ∈ cuts P) (con : ConnectedSet (HasseAdj P.code.rel) T)
    (dis : Disjoint T E) (area : Together P E) (touch : Touches P T E)
    {b : Fin P.code.N} (mb : b ∈ E) (nb : b.val ∉ c) :
    let U := side P c (Slices.label P c b.val) T
    U.Nonempty ∧ Touches P U E := by
  let U := side P c (Slices.label P c b.val) T
  have keep (y) (my : y ∈ E) (ny : y.val ∉ c) :
      ∃ x ∈ U, HasseAdj P.code.rel x y := by
    obtain ⟨x,mx,e⟩ := touch y my
    refine ⟨x,mem_filter.mpr ⟨mx,?_⟩,e⟩
    by_cases cx : x.val ∈ c
    · exact .inl cx
    exact .inr ((same_label P cx ny e).trans (area c hc y my ny b mb nb))
  obtain ⟨a,ma,_⟩ := keep b mb nb
  refine ⟨⟨a,ma⟩,?_⟩
  intro y my
  by_cases cy : y.val ∈ c
  · by_cases meet : ∃ x ∈ T, x.val ∈ c
    · obtain ⟨x,hx,cx⟩ := meet
      exact ⟨x,mem_filter.mpr ⟨hx,.inl cx⟩,cut_edge P hc cx cy
        (fun eq => disjoint_left.mp dis hx (eq.symm ▸ my))⟩
    obtain ⟨x,hx,e⟩ := touch y my
    have nx (v) (hv : v ∈ T) : v.val ∉ c := fun h => meet ⟨v,hv,h⟩
    refine ⟨x,mem_filter.mpr ⟨hx,.inr ?_⟩,e⟩
    have memA := mem_filter.mp ma
    refine con (fun v => Slices.label P c v.val = Slices.label P c b.val)
      ⟨a,memA.1,memA.2.resolve_left (nx a memA.1)⟩ ?_ x hx
    intro u hu v hv eq edge
    exact (same_label P (nx u hu) (nx v hv) (edge.elim id Or.symm)).symm.trans eq
  exact keep y my cy

theorem local_contact (con : ConnectedSet (HasseAdj P.code.rel) D) (ne : D.Nonempty)
    (dis : Disjoint D E) (area : Together P E) (touch : Touches P D E) :
    ∃ T ⊆ D, T.Nonempty ∧ ConnectedSet (HasseAdj P.code.rel) T ∧ Touches P T E ∧
      ∀ z ∈ T, Together P (insert z E) := by
  classical
  let F := D.powerset.filter fun A =>
    A.Nonempty ∧ ConnectedSet (HasseAdj P.code.rel) A ∧ Touches P A E
  have memD : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,con,touch⟩
  obtain ⟨T,mT,minimal⟩ := exists_min_image F Finset.card ⟨D,memD⟩
  obtain ⟨sub,nt,ct,ht⟩ := mem_filter.mp mT
  have td := mem_powerset.mp sub
  refine ⟨T,td,nt,ct,ht,fun z mz c hc => ?_⟩
  have same (nz : z.val ∉ c) (b) (mb : b ∈ E) (nb : b.val ∉ c) :
      Slices.label P c z.val = Slices.label P c b.val := by
    let U := side P c (Slices.label P c b.val) T
    have ut : U ⊆ T := filter_subset _ _
    have ok := side_touches hc ct (dis.mono_left td) area ht mb nb
    have m : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (ut.trans td),
      ok.1,side_connected hc ct _,ok.2⟩
    have eq : U = T := eq_of_subset_of_card_le ut (minimal U m)
    have zu : z ∈ U := eq.symm ▸ mz
    exact (mem_filter.mp zu).2.resolve_left nz
  intro x hx nx y hy ny
  rcases mem_insert.mp hx with rfl | mx
  · rcases mem_insert.mp hy with rfl | my
    · rfl
    exact same nx y my ny
  rcases mem_insert.mp hy with rfl | my
  · exact (same ny x mx nx).symm
  exact area c hc x mx nx y my ny

end HasseJump.Frontier.Exact.Atoms
