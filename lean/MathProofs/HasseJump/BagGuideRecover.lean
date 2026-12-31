import MathProofs.HasseJump.BagGuideTree

/-! # The guide recovered from a tree of calls

A tree of calls that confines its leaves gives a usable guide tree. A terminal call is
one ordinary leaf with its bag. A nonterminal call gives a chain of forks with the bag
`W ∪ S` of at most `5t+1` names and one child per residual component of `S` at a name
of `U` off `S`: the guide tree of the child call on a component the call recurses into,
and an additional leaf `D ∪ S` with at most `p` private names for a component the call
leaves. Every name of `U` occurs and every edge of the graph between two names of `U`
lies in a bag: an edge with both ends off `S` has both ends in one residual component,
and an end in `S` lies in every child. The occurrences are linked, since a child on
the component `D` shares exactly its boundary `(D ∩ W) ∪ S` with the bag above and
distinct residual components are disjoint. So the search from a layout yields a usable
guide tree, whatever became of the layout promise.
-/

namespace HasseJump.Frontier.Detour.Guide

open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W S X Y B U D E : Area n} {t p : ℕ}

/-- The residual components of `S` at the names of `U` off `S`. -/
def residual (G : Fin n → Fin n → Bool) (U S : Area n) : Finset (Area n) :=
  (U \ S).image (fun v => sideOf G univ S v)

/-- A component of `residual` is the residual component at one of its names. -/
theorem residual_mem (hE : E ∈ residual G U S) : ∃ v ∈ U \ S, E = sideOf G univ S v := by
  obtain ⟨v, hv, hside⟩ :=
    mem_image.mp (show E ∈ (U \ S).image (fun v => sideOf G univ S v) from hE)
  exact ⟨v, hv, hside.symm⟩

/-- The residual component at a name of `U` off `S` is a component of `residual`. -/
theorem mem_residual {v : Fin n} (hv : v ∈ U \ S) : sideOf G univ S v ∈ residual G U S :=
  mem_image.mpr ⟨v, hv, rfl⟩

/-- The component of a residual component: a name off `S` whose component it is. -/
theorem residual_comp (hE : E ∈ residual G U S) : ∃ w ∈ univ \ S, E = sideOf G univ S w := by
  obtain ⟨v, hv, hside⟩ := residual_mem hE
  exact ⟨v, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩, hside⟩

/-- A name off `S` lies in its residual component. -/
theorem mem_sideOf_self {v : Fin n} (hv : v ∉ S) : v ∈ sideOf G univ S v :=
  Detour.mem_sideOf.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv⟩, Or.inl rfl⟩

/-- An edge with one end off `S` in a residual component has its other end off `S` in
the same component. -/
theorem sideOf_edge (sym : ∀ u v, G u v = G v u) {u v : Fin n} (e : G u v = true)
    (hu : u ∈ E) (offV : v ∉ S) (comp : ∃ w ∈ univ \ S, E = sideOf G univ S w) : v ∈ E := by
  obtain ⟨w, hw, hE⟩ := comp
  have su : sideOf G univ S u = sideOf G univ S w := sideOf.same sym hw (hE ▸ hu)
  have sv : v ∈ sideOf G univ S u := mem_sideOf (Link.edge e) (mem_sdiff.mpr ⟨mem_univ _, offV⟩)
  rwa [su, ← hE] at sv

/-- Two residual components that share a name are equal. -/
theorem sideOf_eq_of_mem (sym : ∀ u v, G u v = G v u) {E E' : Area n} {z : Fin n}
    (hz : z ∉ S) (comp : ∃ w ∈ univ \ S, E = sideOf G univ S w)
    (comp' : ∃ w' ∈ univ \ S, E' = sideOf G univ S w') (hE : z ∈ E) (hE' : z ∈ E') : E = E' := by
  obtain ⟨w, hw, hEw⟩ := comp
  obtain ⟨w', hw', hEw'⟩ := comp'
  have hzI : z ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hz⟩
  have hzs : z ∈ sideOf G univ S z := mem_sideOf_self hz
  have first : sideOf G univ S w = sideOf G univ S z := by
    rcases sideOf_apart sym hw hzI with h | h
    · exact h
    · have hm : z ∈ sideOf G univ S w ∩ sideOf G univ S z :=
        mem_inter.mpr ⟨by rw [← hEw]; exact hE, hzs⟩
      rw [Finset.disjoint_iff_inter_eq_empty.mp h] at hm
      simp at hm
  have second : sideOf G univ S w' = sideOf G univ S z := by
    rcases sideOf_apart sym hw' hzI with h | h
    · exact h
    · have hm : z ∈ sideOf G univ S w' ∩ sideOf G univ S z :=
        mem_inter.mpr ⟨by rw [← hEw']; exact hE', hzs⟩
      rw [Finset.disjoint_iff_inter_eq_empty.mp h] at hm
      simp at hm
  rw [hEw, hEw', first, second]

/-- A chain of forks with the bag `X` over the members of `F`: a linked node of at most
`5t+1` names with one child `f D` per member `D` of `F`. -/
theorem exists_spine (F : Finset (Area n)) (f : Area n → GuideTree n) (X : Area n)
    (linked : ∀ D ∈ F, (f D).Linked) (lift : ∀ D ∈ F, X ∩ (f D).names ⊆ (f D).bag)
    (apart : ∀ D ∈ F, ∀ E ∈ F, D ≠ E → (f D).names ∩ (f E).names ⊆ X)
    (sized : ∀ D ∈ F, (f D).Sized t p X) (ord : X.card ≤ 5*t+1) :
    ∃ g : GuideTree n, g.bag = X ∧ g.names = X ∪ F.biUnion (fun D => (f D).names) ∧
      g.Linked ∧ g.Sized t p X ∧ g.bags = insert X (F.biUnion (fun D => (f D).bags)) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨.tip X, rfl, by simp [GuideTree.names], trivial, Or.inl ord, by simp [GuideTree.bags]⟩
  | insert D F hD ih =>
    obtain ⟨g, bag, names, linked', sized', bags⟩ :=
      ih (fun E hE => linked E (mem_insert_of_mem hE))
        (fun E hE => lift E (mem_insert_of_mem hE))
        (fun E hE E' hE' ne => apart E (mem_insert_of_mem hE) E' (mem_insert_of_mem hE') ne)
        (fun E hE => sized E (mem_insert_of_mem hE))
    have sides : (f D).names ∩ g.names ⊆ X := by
      intro x hx
      have hxg : x ∈ X ∪ F.biUnion (fun E => (f E).names) := by
        rw [← names]; exact (mem_inter.mp hx).2
      rcases mem_union.mp hxg with h | h
      · exact h
      · obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp h
        exact apart D (mem_insert_self _ _) E (mem_insert_of_mem hE)
          (fun eq => hD (eq ▸ hE)) (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxE⟩)
    refine ⟨.fork X (f D) g, rfl, ?_, ⟨linked D (mem_insert_self _ _), linked',
      lift D (mem_insert_self _ _), by rw [bag]; exact inter_subset_left, sides⟩,
      ⟨ord, sized D (mem_insert_self _ _), sized'⟩, ?_⟩
    · ext x
      simp only [GuideTree.names, names, Finset.biUnion_insert, mem_union, mem_biUnion]
      tauto
    · simp [GuideTree.bags, bags]

/-- A tree of calls that confines its leaves gives a usable guide tree on the names of
its current set whose root bag holds the boundary. -/
theorem Call.recover (sym : ∀ u v, G u v = G v u) {c : Call t p G U B} (conf : c.Confined) :
    ∃ g : GuideTree n, g.Usable G t p ∧ g.names = U ∧ B ∩ U ⊆ g.bag := by
  induction c with
  | @single G U B small =>
    refine ⟨.tip U, ⟨by show U.card ≤ 5*t+1; omega, ?_, trivial,
      Or.inl (by show U.card ≤ 5*t+1; omega)⟩, rfl, ?_⟩
    · intro u hu v hv e
      exact ⟨U, by simp [GuideTree.bags], hu, hv⟩
    · intro x hx
      exact (mem_inter.mp hx).2
  | @split G U B big W S pad marks inside test size withinS comps apart shape within fits kids ih =>
    obtain ⟨leaves, kidsConf⟩ := conf
    -- the children of the node, one per residual component
    have child : ∀ E ∈ residual G U S, ∃ g : GuideTree n, g.Linked ∧ g.Sized t p (W ∪ S) ∧
        g.names = E ∪ S ∧ g.Covers G ∧ (W ∪ S) ∩ g.names ⊆ g.bag := by
      intro E hE
      obtain ⟨v, hv, hside⟩ := residual_mem hE
      subst hside
      by_cases hcomp : sideOf G univ S v ∈ comps
      · obtain ⟨g, hu, hn, hb⟩ := ih _ hcomp (induced_sym sym) (kidsConf ⟨_, hcomp⟩ (Finset.mem_attach _ _))
        have sub : g.names ⊆ sideOf G univ S v ∪ S := by rw [hn]
        refine ⟨g, hu.2.2.1, GuideTree.Sized.root hu.1 hu.2.2.2, hn,
          GuideTree.Covers.induced sub hu.2.1, ?_⟩
        intro x hx
        have hxs : x ∈ sideOf G univ S v ∪ S := by rw [← hn]; exact (mem_inter.mp hx).2
        by_cases hS : x ∈ S
        · exact hb (mem_inter.mpr ⟨mem_union_right _ hS, hxs⟩)
        · have hW : x ∈ W := (mem_union.mp (mem_inter.mp hx).1).resolve_right hS
          have hE' : x ∈ sideOf G univ S v := (mem_union.mp hxs).resolve_right hS
          exact hb (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mpr ⟨hE', hW⟩), hxs⟩)
      · obtain ⟨small, _⟩ := leaves v hv hcomp
        have sub : (sideOf G univ S v ∪ S) \ (W ∪ S) ⊆ sideOf G univ S v := by
          intro x hx
          rcases mem_union.mp (mem_sdiff.mp hx).1 with h | h
          · exact h
          · exact absurd (mem_union_right _ h) (mem_sdiff.mp hx).2
        exact ⟨.tip (sideOf G univ S v ∪ S), trivial,
          Or.inr ((card_le_card sub).trans small), rfl,
          fun u hu v hv _ => ⟨_, Finset.mem_singleton.mpr rfl, hu, hv⟩,
          fun x hx => (mem_inter.mp hx).2⟩
    let f : Area n → GuideTree n := fun E =>
      if h : E ∈ residual G U S then Classical.choose (child E h) else GuideTree.tip ∅
    have fspec : ∀ E ∈ residual G U S, (f E).Linked ∧ (f E).Sized t p (W ∪ S) ∧
        (f E).names = E ∪ S ∧ (f E).Covers G ∧ (W ∪ S) ∩ (f E).names ⊆ (f E).bag := by
      intro E hE
      have eq : f E = Classical.choose (child E hE) := dite_eq_left hE
      rw [eq]
      exact Classical.choose_spec (child E hE)
    -- every residual component lies inside `U`
    have insideF : ∀ E ∈ residual G U S, E ⊆ U := by
      intro E hE
      obtain ⟨v, hv, hside⟩ := residual_mem hE
      subst hside
      by_cases hcomp : sideOf G univ S v ∈ comps
      · exact within _ hcomp
      · exact (leaves v hv hcomp).2
    -- distinct residual components are disjoint, so their children share at most `S`
    have apartF : ∀ E ∈ residual G U S, ∀ E' ∈ residual G U S, E ≠ E' →
        (f E).names ∩ (f E').names ⊆ W ∪ S := by
      intro E hE E' hE' ne
      obtain ⟨v, hv, hsideE⟩ := residual_mem hE
      obtain ⟨w, hw, hsideE'⟩ := residual_mem hE'
      subst hsideE'
      subst hsideE
      have disj : Disjoint (sideOf G univ S v) (sideOf G univ S w) :=
        (sideOf_apart sym (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
          (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)).resolve_left (fun h => ne h)
      intro x hx
      have hx1 : x ∈ sideOf G univ S v ∪ S := by
        rw [← (fspec _ hE).2.2.1]; exact (mem_inter.mp hx).1
      have hx2 : x ∈ sideOf G univ S w ∪ S := by
        rw [← (fspec _ hE').2.2.1]; exact (mem_inter.mp hx).2
      rcases mem_union.mp hx1 with h | h
      · rcases mem_union.mp hx2 with h' | h'
        · have hm : x ∈ sideOf G univ S v ∩ sideOf G univ S w := mem_inter.mpr ⟨h, h'⟩
          rw [Finset.disjoint_iff_inter_eq_empty.mp disj] at hm
          simp at hm
        · exact mem_union_right _ h'
      · exact mem_union_right _ h
    obtain ⟨g, bag, names, linked, sized, bags⟩ :=
      exists_spine (residual G U S) f (W ∪ S) (fun E hE => (fspec E hE).1)
        (fun E hE => (fspec E hE).2.2.2.2) apartF (fun E hE => (fspec E hE).2.1)
        (bag_size marks size)
    have namesU : g.names = U := by
      rw [names]
      refine le_antisymm ?_ ?_
      · refine union_subset (union_subset inside withinS) ?_
        intro x hx
        obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
        rw [(fspec E hE).2.2.1] at hxE
        exact union_subset (insideF E hE) withinS hxE
      · intro u hu
        by_cases huS : u ∈ S
        · exact mem_union_left _ (mem_union_right _ huS)
        · have hres : sideOf G univ S u ∈ residual G U S :=
            mem_residual (mem_sdiff.mpr ⟨hu, huS⟩)
          have hnames : u ∈ (f (sideOf G univ S u)).names := by
            rw [(fspec _ hres).2.2.1]
            exact mem_union_left _ (mem_sideOf_self huS)
          exact mem_union_right _ (mem_biUnion.mpr ⟨_, hres, hnames⟩)
    have covers : g.Covers G := by
      intro u hu v hv e
      rw [namesU] at hu hv
      -- the residual component of a name of `U` off `S`
      have comp_of : ∀ z ∈ U, z ∉ S →
          sideOf G univ S z ∈ residual G U S ∧ z ∈ sideOf G univ S z := by
        intro z hz hzS
        exact ⟨mem_residual (mem_sdiff.mpr ⟨hz, hzS⟩), mem_sideOf_self hzS⟩
      -- an edge between two names of a child lies in a bag of the child
      have cover : ∀ E ∈ residual G U S, u ∈ E ∪ S → v ∈ E ∪ S →
          ∃ q ∈ g.bags, u ∈ q ∧ v ∈ q := by
        intro E hE huE hvE
        have hcu : u ∈ (f E).names := by rw [(fspec E hE).2.2.1]; exact huE
        have hcv : v ∈ (f E).names := by rw [(fspec E hE).2.2.1]; exact hvE
        obtain ⟨q, hq, hqu, hqv⟩ := (fspec E hE).2.2.2.1 u hcu v hcv e
        refine ⟨q, ?_, hqu, hqv⟩
        rw [bags]
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨E, hE, hq⟩)
      by_cases hus : u ∈ S
      · by_cases hvs : v ∈ S
        · exact ⟨W ∪ S, by rw [bags]; exact mem_insert_self _ _,
            mem_union_right _ hus, mem_union_right _ hvs⟩
        · obtain ⟨hE, hvE⟩ := comp_of v hv hvs
          exact cover _ hE (mem_union_right _ hus) (mem_union_left _ hvE)
      · obtain ⟨hE, huE⟩ := comp_of u hu hus
        by_cases hvs : v ∈ S
        · exact cover _ hE (mem_union_left _ huE) (mem_union_right _ hvs)
        · exact cover _ hE (mem_union_left _ huE) (mem_union_left _ (sideOf_edge sym e huE hvs (residual_comp hE)))
    exact ⟨g, ⟨by rw [bag]; exact bag_size marks size, covers, linked, by rw [← bag] at sized; exact sized⟩,
      namesU, by rw [bag]; intro x hx; exact mem_union_left _ (pad (mem_inter.mp hx).1)⟩

/-- From a layout of the graph with blocks of at most `p` vertices, the guide search
gives a usable guide tree on all names. -/
theorem GuideTree.exists_of_layout (sym : ∀ u v, G u v = G v u) {L : Finset (Area n)}
    (layout : Select.Layout G t L univ) (blocks : ∀ C ∈ L, C.card ≤ p) :
    ∃ g : GuideTree n, g.Usable G t p ∧ g.names = univ := by
  obtain ⟨c, hc⟩ := Call.exists_confined sym layout blocks
  obtain ⟨g, hu, hn, _⟩ := c.recover sym hc
  exact ⟨g, hu, hn⟩

end HasseJump.Frontier.Detour.Guide
