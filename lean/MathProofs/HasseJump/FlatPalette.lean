import MathProofs.HasseJump.FlatLinks
import MathProofs.HasseJump.ExpressionHasse

/-! # Equality of both least palettes at height at most two

Reversing the selected links preserves all instructions. This also
identifies the least lengths at every common feasible palette.
-/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Term Finset Search

variable {V K : Type} [DecidableEq V] [DecidableEq K] {D : V → V → Prop} [DecidableRel D]
  {t : Term V K}

theorem safe (short : Shallow D) (ctx : t.Context false (und D)) :
    ∀ x ∈ t.verts, ∀ y ∈ t.verts, (direct D t).edge true x y → D x y := by
  induction t with
  | empty i => exact fun _ _ _ _ e => False.elim e
  | leaf a i => exact fun _ _ _ _ e => False.elim e
  | paint i j t ih => exact ih ctx.paint
  | fork l r il ir =>
    intro x _ y _ e
    rw [direct,edge,support,support] at e
    rcases e with ⟨hx,hy,e⟩ | ⟨hx,hy,e⟩
    · exact il ctx.left x hx y hy e
    · exact ir ctx.right x hx y hy e
  | link i j t ih =>
    intro x hx y hy e
    simp only [direct,edge,rect,colors,Bool.true_eq_false,false_and,or_false] at e
    exact e.elim (ih ctx.link x hx y hy) fun z => link_safe short ctx hx hy z.1 z.2

theorem presents (short : Shallow D) (h : t.Presents false (und D)) :
    (direct D t).Presents true D := by
  have sub (x y) := safe short h.context x (h.2.1 x) y (h.2.1 y)
  refine ⟨valid D h.1,fun x => by rw [support]; exact h.2.1 x,fun x y => ⟨sub x y,?_⟩⟩
  intro xy
  have e := (undirected D t x y).mpr ((h.2.2 x y).mpr (.inl xy))
  exact ((symmetric_read _ x y).mp e).resolve_right fun yx => short x y x xy (sub y x yx)

omit [DecidableRel D] in
theorem forget (h : t.Presents true D) : t.Presents false (und D) :=
  ⟨h.1,h.2.1,fun x y => (symmetric_read t x y).trans (or_congr (h.2.2 x y) (h.2.2 y x))⟩

variable {p : Poset} {k : ℕ}

theorem shallow (h : p.code.height ≤ 2) : Shallow (Covers p.code.rel) := by
  have cap : HeightLE p.code.rel p.code.height :=
    csInf_mem (s := {n | HeightLE p.code.rel n})
      ⟨p.code.N,fun s _ => (card_le_univ s).trans_eq (Fintype.card_fin _)⟩
  intro x y z a b
  have xy := a.1
  have yz := b.1
  have xz := p.isPoset.trans x y z xy yz
  have ne (u v) (uv : p.code.rel u v) : u ≠ v := by
    rintro rfl
    exact p.isPoset.irrefl u uv
  have size : ({x,y,z} : Finset _).card = 3 := by
    simp [ne x y xy,ne y z yz,ne x z xz]
  have bound : ({x,y,z} : Finset _).card ≤ 2 := by
    refine (cap {x,y,z} ?_).trans h
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (diff rfl).elim | exact .inl xy | exact .inl xz | exact .inl yz |
        exact .inr xy | exact .inr xz | exact .inr yz
  omega

theorem length_iff (h : p.code.height ≤ 2) (k n : ℕ) :
    (∃ u : Term (Fin p.code.N) (Fin k),
      u.Presents true (Covers p.code.rel) ∧ u.nodes ≤ n) ↔
    ∃ t : Term (Fin p.code.N) (Fin k),
      t.Presents false (und (Covers p.code.rel)) ∧ t.nodes ≤ n := by
  constructor
  · rintro ⟨u,hu,s⟩
    exact ⟨u,forget hu,s⟩
  · rintro ⟨t,ht,s⟩
    exact ⟨_,presents (shallow h) ht,(size _ _).trans_le s⟩

theorem equal_width (h : p.code.height ≤ 2) : directedWidth p = coverWidth p := by
  obtain ⟨t,ht,_⟩ := (cover_spec p).2.2
  exact le_antisymm (((directed_spec p).2.1 _).mp ⟨_,presents (shallow h) ht⟩)
    (width_comparison p).1

theorem shortest (h : p.code.height ≤ 2) {t : Term (Fin p.code.N) (Fin k)}
    (ht : t.Presents false (und (Covers p.code.rel)))
    (best : ∀ s : Term (Fin p.code.N) (Fin k),
      s.Presents false (und (Covers p.code.rel)) → t.nodes ≤ s.nodes) :
    (direct (Covers p.code.rel) t).Presents true (Covers p.code.rel) ∧
      ∀ s : Term (Fin p.code.N) (Fin k), s.Presents true (Covers p.code.rel) →
        (direct (Covers p.code.rel) t).nodes ≤ s.nodes :=
  ⟨presents (shallow h) ht,fun _ hs => (size _ _).trans_le (best _ (forget hs))⟩

end HasseJump.Clique.Flat
