import URMRestriction

namespace URMPortEncoding
open Function URMCliquePorts
variable {V : Type*} [Finite V] {G : V → V → Prop} {p : V → V}

private theorem cycle_exists (f : V → V) (x : V) : (periodicPts f).Nonempty := by
  obtain ⟨m,n,e,h⟩ : ∃ m n, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  wlog lt : m < n generalizing m n
  · exact this n m e.symm h.symm (by omega)
  refine ⟨f^[m] x, mk_mem_periodicPts (n := n-m) (by omega) ?_⟩
  change f^[n-m] (f^[m] x) = _
  rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, e]

/-- A nonempty set of representatives disjoint from its mates has a sink
among the alternative edges to the mates of those representatives. -/
theorem representative_sink (h : UniqueMate G p) (sym : ∀ ⦃x y⦄, G x y → G y x)
    (A : Set V) (ne : A.Nonempty) (sep : ∀ x ∈ A, p x ∉ A) :
    ∃ x ∈ A, ∀ y ∈ A, G x (p y) → y = x := by
  classical
  by_contra! bad
  obtain ⟨z,hz⟩ := ne
  have step (x : V) : ∃ y ∈ A, x ∈ A → G x (p y) ∧ y ≠ x := by
    by_cases hx : x ∈ A
    · obtain ⟨y,hy,e,n⟩ := bad x hx
      exact ⟨y,hy,fun _ => ⟨e,n⟩⟩
    exact ⟨z,hz,fun i => (hx i).elim⟩
  choose f hf using step
  let C := periodicPts f
  have sub : C ⊆ A := by
    intro x hx
    obtain ⟨y,rfl⟩ := periodicPts_subset_range hx
    exact (hf y).1
  let g := fun x => if x ∈ C then f x else x
  have onC (x) (hx : x ∈ C) : g x = f x := by simp [g,hx]
  have offC (x) (hx : x ∉ C) : g x = x := by simp [g,hx]
  have sur : Surjective g := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨y,hy,e⟩ := (bijOn_periodicPts f).surjOn hx
      exact ⟨y,(onC y hy).trans e⟩
    exact ⟨x,offC x hx⟩
  let σ := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  let q := fun x => σ.symm (p (σ x))
  have inv (x) : q (q x) = x := by
    simp only [q, Equiv.apply_symm_apply,
      h.1.inv (σ x), Equiv.symm_apply_apply]
  have move (x) (hx : x ∈ C) : q x = p (f x) := by
    apply σ.injective
    rw [show σ (q x) = p (σ x) from σ.apply_symm_apply _, show σ x = f x from onC x hx]
    exact (offC _ (fun k => sep _ (hf x).1 (sub k))).symm
  have m : IsMatching G q := by
    refine ⟨inv, ?_, ?_⟩
    · intro x e
      apply h.1.ne (σ x)
      exact (σ.apply_symm_apply _).symm.trans (congrArg σ e)
    · intro x
      by_cases hx : x ∈ C
      · rw [move x hx]
        exact ((hf x).2 (sub hx)).1
      by_cases hy : q x ∈ C
      · apply sym
        have e := ((hf (q x)).2 (sub hy)).1
        rwa [← move _ hy, inv] at e
      have eq : q x = p x := calc
        _ = σ (q x) := (offC _ hy).symm
        _ = p (σ x) := σ.apply_symm_apply _
        _ = p x := congrArg p (offC _ hx)
      rw [eq]
      exact h.1.edge x
  obtain ⟨x,hx⟩ := cycle_exists f z
  exact ((hf x).2 (sub hx)).2 (h.1.inv.injective
    ((move x hx).symm.trans (congrFun (h.2 q m) x)))


/-- On a bipartite graph each nonempty closed set even has a leaf. -/
theorem bridges_of_bipartite (h : UniqueMate G p) (sym : ∀ ⦃x y⦄, G x y → G y x)
    (side : V → Prop) (cross : ∀ ⦃x y⦄, G x y → (side x ↔ ¬ side y)) :
    Bridges G p := by
  classical
  intro X ne closed
  let A := {x | x ∈ X ∧ side x}
  have flip (x) := cross (h.1.edge x)
  have an : A.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    by_cases i : side x
    · exact ⟨x,hx,i⟩
    exact ⟨p x,closed x hx, Classical.byContradiction fun n => i ((flip x).mpr n)⟩
  have sep : ∀ x ∈ A, p x ∉ A := fun x hx k => (flip x).mp hx.2 k.2
  obtain ⟨u,hu,sink⟩ := representative_sink h sym A an sep
  refine ⟨{u}, Set.singleton_subset_iff.mpr hu.1, u, rfl, h.1.ne u, ?_⟩
  intro x hx y _ hy e
  have xu : x = u := hx
  subst x
  have py : p y ∈ A := ⟨closed y hy, (cross (sym (h.1.edge y))).mpr ((cross e).mp hu.2)⟩
  have eq := sink (p y) py (by rw [h.1.inv]; exact e)
  exact ⟨rfl,by rw [← eq, h.1.inv]⟩

end URMPortEncoding
