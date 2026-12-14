import MathProofs.ProjectiveNine.Facial

namespace ProjectiveNine.Facial
open SimpleGraph Finset
variable {F V : Type} [DecidableEq V] {G : SimpleGraph V} (C : Facial G F)

/-- Two vertices of a proper intersection exhaust the intersection. -/
theorem common {x y f g} (d : f ≠ g) (n : x ≠ y)
    (a : x ∈ C.rim f) (b : x ∈ C.rim g) (l : y ∈ C.rim f) (r : y ∈ C.rim g) :
    C.rim f ∩ C.rim g = {x,y} := by
  exact (eq_of_subset_of_card_le
    (insert_subset (mem_inter.mpr ⟨a,b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨l,r⟩)))
    ((C.cap d).trans (card_pair n).ge)).symm

variable [Fintype V] [DecidableRel G.Adj] (cubic : G.IsRegularOfDegree 3)
include cubic

theorem neighbors (x : V) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ y, G.Adj x y ↔ y = a ∨ y = b ∨ y = c := by
  obtain ⟨a,b,c,e,f,g,h⟩ := card_eq_three.mp ((G.card_neighborFinset_eq_degree x).trans (cubic x))
  exact ⟨a,b,c,e,f,g,fun y => by rw [← G.mem_neighborFinset,h]; simp⟩

theorem shared {x f g} (d : f ≠ g) (a : x ∈ C.rim f) (b : x ∈ C.rim g) :
    ∃ y, G.Adj x y ∧ C.rim f ∩ C.rim g = {x,y} := by
  let S := G.neighborFinset x
  have two (i) (h : x ∈ C.rim i) : 2 ≤ (C.rim i ∩ S).card := by
    obtain ⟨y,z,n,l,r,p,q⟩ := C.turn h
    rw [← card_pair n]
    exact card_le_card (insert_subset (mem_inter.mpr ⟨p,(G.mem_neighborFinset _ _).mpr l⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨q,(G.mem_neighborFinset _ _).mpr r⟩)))
  have u := card_union_add_card_inter (C.rim f ∩ S) (C.rim g ∩ S)
  have j : (C.rim f ∩ S ∪ C.rim g ∩ S).card ≤ 3 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans
      ((G.card_neighborFinset_eq_degree x).trans (cubic x)).le
  have i := two f a
  have k := two g b
  obtain ⟨y,t⟩ := card_pos.mp (show 0 < (C.rim f ∩ S ∩ (C.rim g ∩ S)).card by omega)
  simp only [mem_inter,S,mem_neighborFinset] at t
  exact ⟨y,t.1.2,C.common d t.1.2.ne a b t.1.1 t.2.1⟩

theorem unique {x y f g h} (d : f ≠ g) (e : f ≠ h) (l : g ≠ h)
    (a : x ∈ C.rim f) (b : x ∈ C.rim g) (c : x ∈ C.rim h)
    (j : y ∈ C.rim f) (k : y ∈ C.rim g) (m : y ∈ C.rim h) : x = y := by
  by_contra n
  obtain ⟨z,t,r⟩ := C.shared cubic d a b
  have yz := mem_inter.mpr ⟨j,k⟩
  rw [r,mem_insert,mem_singleton] at yz
  have eq := yz.resolve_left (Ne.symm n)
  subst z
  have other (i) (p : x ∈ C.rim i) : ∃ u, G.Adj x u ∧ u ≠ y ∧ u ∈ C.rim i := by
    obtain ⟨u,v,w,hu,hv,au,av⟩ := C.turn p
    by_cases q : u = y
    · exact ⟨v,hv,q ▸ w.symm,av⟩
    · exact ⟨u,hu,q,au⟩
  obtain ⟨u,hu,nu,au⟩ := other f a
  obtain ⟨v,hv,nv,av⟩ := other g b
  obtain ⟨w,hw,nw,aw⟩ := other h c
  have miss {i o s} (q : i ≠ o) (xi : x ∈ C.rim i) (xo : x ∈ C.rim o)
      (yi : y ∈ C.rim i) (yo : y ∈ C.rim o) (si : s ∈ C.rim i)
      (xs : G.Adj x s) (sy : s ≠ y) : s ∉ C.rim o := by
    intro so
    have p := mem_inter.mpr ⟨si,so⟩
    rw [C.common q n xi xo yi yo,mem_insert,mem_singleton] at p
    exact p.elim xs.ne.symm sy
  have uv := miss d a b j k au hu nu
  have uw := miss e a c j m au hu nu
  have vw := miss l b c k m av hv nv
  obtain ⟨i,o,s,_,_,_,all⟩ := neighbors cubic x
  have := (all y).mp t
  have := (all u).mp hu
  have := (all v).mp hv
  have := (all w).mp hw
  grind

/-- Two faces through a fixed edge and a unique third sector. -/
theorem sectors [Fintype F] [DecidableEq F] (x : V) :
    (univ.filter fun f => x ∈ C.rim f).card = 3 := by
  obtain ⟨a,b,c,d,e,t,all⟩ := neighbors cubic x
  have xa := (all a).mpr (Or.inl rfl)
  have xb := (all b).mpr (Or.inr (Or.inl rfl))
  obtain ⟨f,g,n,xf,xg,af,ag⟩ := C.on_edge xa
  have only (i) (p : x ∈ C.rim i) (q : a ∈ C.rim i) : i = f ∨ i = g := by
    by_contra! r
    exact xa.ne (C.unique cubic r.1 r.2 n p xf xg q af ag)
  have third : ∃ h, x ∈ C.rim h ∧ a ∉ C.rim h := by
    obtain ⟨i,j,k,xi,xj,bi,bj⟩ := C.on_edge xb
    by_contra! bad
    have p := mem_inter.mpr ⟨bi,bj⟩
    rw [C.common k xa.ne xi xj (bad _ xi) (bad _ xj),mem_insert,mem_singleton] at p
    exact p.elim xb.ne.symm d.symm
  obtain ⟨h,xh,nh⟩ := third
  have both (i) (p : x ∈ C.rim i) (q : a ∉ C.rim i) : b ∈ C.rim i ∧ c ∈ C.rim i := by
    obtain ⟨u,v,w,l,r,s,z⟩ := C.turn p
    have := (all u).mp l
    have := (all v).mp r
    grind
  have last (i) (p : x ∈ C.rim i) (q : a ∉ C.rim i) : i = h := by
    by_contra ne
    have m := both i p q
    have v := both h xh nh
    have u := mem_inter.mpr ⟨m.2,v.2⟩
    rw [C.common ne xb.ne p xh m.1 v.1,mem_insert,mem_singleton] at u
    exact u.elim ((all c).mpr (.inr (.inr rfl))).ne.symm t.symm
  have eq : (univ.filter fun f => x ∈ C.rim f) = {f,g,h} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro p
      by_cases q : a ∈ C.rim i
      · exact (only i p q).imp_right Or.inl
      · exact .inr (.inr (last i p q))
    · rintro (rfl|rfl|rfl) <;> assumption
  exact card_eq_three.mpr ⟨f,g,h,n,fun p => nh (p ▸ af),fun p => nh (p ▸ ag),eq⟩

end ProjectiveNine.Facial
