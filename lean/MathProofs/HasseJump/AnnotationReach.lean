import MathProofs.HasseJump.AnnotationPoints

/-! # The two reachability tests seen by the root -/

namespace HasseJump.Clique.Verifier

variable {V K : Type} {g : Graph V K} {p q : K → Prop} {x y : V}

private def links (g : Graph V K) (rev : Bool) (v w : V) :=
  g.edge false v w ∨ (rev = true ∧ g.edge true w v)

private theorem cut_closed_iff (g : Graph V K) (rev : Bool) (U : V → Prop) :
    ¬ across (base (g.mark U)) rev ↔ ∀ v w, links g rev v w → U v → U w := by
  change ¬ ((∃ v w, g.edge false v w ∧ U v ∧ ¬ U w) ∨
    (rev = true ∧ ∃ v w, g.edge true v w ∧ ¬ U v ∧ U w)) ↔ _
  constructor
  · intro h v w e hv
    by_contra hw
    rcases e with e | ⟨r,e⟩
    · exact h (Or.inl ⟨v,w,e,hv,hw⟩)
    · exact h (Or.inr ⟨r,w,v,e,hw,hv⟩)
  · rintro h (⟨v,w,e,hv,hw⟩ | ⟨r,v,w,e,hv,hw⟩)
    · exact hw (h v w (Or.inl e) hv)
    · exact hv (h w v (Or.inr ⟨r,e⟩) hw)

private theorem read_path (rev : Bool) (hx : Names g p x) (hy : Names g q y) :
    reaches (tests.layer.view g) rev p q ↔ CutPath (links g rev) x y := by
  constructor
  · intro h U hv closed
    exact (here_iff U hy).mp (h _ ⟨U,rfl⟩ ((here_iff U hx).mpr hv)
      ((cut_closed_iff g rev U).mpr closed))
  · rintro h _ ⟨U,rfl⟩ hv closed
    exact (here_iff U hy).mpr (h U ((here_iff U hx).mp hv)
      ((cut_closed_iff g rev U).mp closed))

theorem reaches_iff (hx : Names g p x) (hy : Names g q y) :
    reaches (tests.layer.view g) false p q ↔ CutPath (g.edge false) x y := by
  have e : links g false = g.edge false := by
    funext v w
    simp [links]
  rw [read_path false hx hy,e]

theorem reverse_iff (hx : Names g p x) (hy : Names g q y) :
    reaches (tests.layer.view g) true p q ↔
      CutPath (fun v w => g.edge false v w ∨ g.edge true w v) x y := by
  have e : links g true = fun v w => g.edge false v w ∨ g.edge true w v := by
    funext v w
    simp [links]
  rw [read_path true hx hy,e]

theorem precedes_iff (hx : Names g p x) (hy : Names g q y) :
    precedes (tests.layer.view g) p q ↔ StrictPath (g.edge false) x y := by
  exact and_congr (not_congr (same_iff hx hy)) (reaches_iff hx hy)

end HasseJump.Clique.Verifier
