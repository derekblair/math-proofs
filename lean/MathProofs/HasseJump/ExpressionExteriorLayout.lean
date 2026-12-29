import MathProofs.HasseJump.ExpressionExteriorExact

/-! # Sufficient supports without a prescribed tree or colour names

Each split pays the sum of its two row counts. The guide need only
contain the cuts of one such layout. The output term may use overlapping
palettes at unions and need not parse along those particular splits.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset Cuts

variable {V : Type} [DecidableEq V] [Fintype V]
  {G : V → V → Prop} [DecidableRel G] {D : Finset V → Prop}
  {k b : ℕ} {S : Finset V}

inductive Layout (G : V → V → Prop) [DecidableRel G] (D : Finset V → Prop) (b : ℕ) :
    Finset V → Prop where
  | base {S : Finset V} (listed : D S) (small : S.card ≤ 1) : Layout G D b S
  | split {A B : Finset V} (left : Layout G D b A) (right : Layout G D b B)
      (listed : D (A ∪ B)) (a : A.Nonempty) (c : B.Nonempty) (sep : Disjoint A B)
      (joint : load G A + load G B ≤ b) : Layout G D b (A ∪ B)

theorem layout_of_context {d : Bool} {t : Term V (Fin k)} (h : t.Context d G)
    (g : Guided D t) : Layout G D (min (k+k) (Fintype.card V)) t.verts := by
  induction t with
  | empty i => exact .base g (by simp [verts])
  | leaf x i => exact .base g (by simp [verts])
  | paint i j t ih => exact ih h.paint g
  | link i j t ih => exact ih h.link g
  | fork l r il ir =>
    have a := il h.left g.2.1
    have c := ir h.right g.2.2
    rw [verts]
    rcases eq_empty_or_nonempty l.verts with e | u
    · rw [e,empty_union]
      exact c
    rcases eq_empty_or_nonempty r.verts with e | v
    · rw [e,union_empty]
      exact a
    have sep : Disjoint l.verts r.verts := disjoint_left.mpr fun x hx => h.valid.2.2 x hx
    refine .split a c g.1 u v sep (le_min
      (Nat.add_le_add (twins_bound h.left.outside) (twins_bound h.right.outside)) ?_)
    refine (Nat.add_le_add (load_le G _) (load_le G _)).trans ?_
    rw [← card_union_of_disjoint sep]
    exact card_le_univ _

omit [Fintype V] in
theorem Guided.links {t : Term V (Fin b)} (h : Guided D t) (ps : List (Fin b × Fin b)) :
    Guided D (Term.links ps t) := by
  induction ps with
  | nil => exact h
  | cons _ _ ih => exact ih

omit [Fintype V] in
theorem Guided.paints {t : Term V (Fin b)} (h : Guided D t) (f : Fin b → Fin b)
    (ks : List (Fin b)) : Guided D (Term.paints f ks t) := by
  induction ks with
  | nil => exact h
  | cons _ _ ih =>
    rw [Term.paints]
    split <;> exact ih

theorem Layout.draw {g : V → Fin k} (p : Layout G D b S) (irr : ∀ x, ¬ G x x)
    (pos : 0 < k) (le : b ≤ k) (labels : Names G S g) :
    ∃ t, Drawing G S g t ∧ Guided D t := by
  induction p generalizing g with
  | @base S listed small =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨.empty ⟨0,pos⟩,⟨trivial,rfl,trivial,by simp,by simp,by simp⟩,listed⟩
    have eq : S = {v} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => card_le_one.mp small x hx v hv,fun e => e.symm ▸ hv⟩
    subst S
    refine ⟨.leaf v (g v),⟨trivial,rfl,trivial,?_,?_,?_⟩,listed⟩
    · simp [color]
    · simp [edge,irr]
    · simp [nodes,Nat.add_comm]
  | @split A B _ _ listed a d sep joint il ir =>
    obtain ⟨c,l,r,ne⟩ := siblings G pos sep (joint.trans le)
    have raw : Banks G A B c := ⟨l,r,ne⟩
    obtain ⟨σ,f,idem,send⟩ := align _ _ _ (raw.coarsen labels)
    have banks := raw.rotate σ
    obtain ⟨u,hu,gu⟩ := il banks.left
    obtain ⟨v,hv,gv⟩ := ir banks.right
    obtain ⟨t,ok,ps,rfl⟩ := Drawing.join_shape a d sep banks hu hv f idem send
    have both : Guided D (fork u v) := ⟨by rw [hu.support,hv.support]; exact listed,gu,gv⟩
    exact ⟨_,ok,(both.links ps).paints f _⟩

end HasseJump.Clique.Search.Exterior
