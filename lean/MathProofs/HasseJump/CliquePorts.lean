import MathProofs.HasseJump.CliqueOrient

/-! # Exposed endpoints in a directed presentation

Only the two inclusions from covers to presentation arcs to comparisons
are needed. The result therefore applies to a DAG with redundant arcs as
well as to the oriented Hasse expression.
-/

namespace HasseJump.Clique
open HasseTreedepth Term Finset

variable {V K : Type}

/-- A syntactic occurrence, including cuts just before or after a unary node. -/
inductive Below (u : Term V K) : Term V K → Prop
  | root : Below u u
  | left {l r} : Below u l → Below u (fork l r)
  | right {l r} : Below u r → Below u (fork l r)
  | paint {i j t} : Below u t → Below u (Term.paint i j t)
  | link {i j t} : Below u t → Below u (Term.link i j t)

variable [DecidableEq V] [DecidableEq K] {t u : Term V K}

theorem Below.context {d : Bool} {D : V → V → Prop}
    (where_ : Below u t) (h : t.Context d D) : u.Context d D := by
  induction where_ with
  | root => exact h
  | left _ ih => exact ih h.left
  | right _ ih => exact ih h.right
  | paint _ ih => exact ih h.paint
  | link _ ih => exact ih h.link

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {S : V → V → Bool} {D : V → V → Prop}

def ports (u : Term V K) (S : V → V → Bool) (out : Bool) : Finset V :=
  u.verts.filter fun x => ∃ z, z ∉ u.verts ∧ (if out then S x z else S z x) = true

private theorem forced_pair (feas : Feasible (coversB lt) S) {a b x y : V}
    (ax : S a x = true) (by' : S b y = true) (ay : lt a y) (bx : lt b x) :
    a = b ∧ x = y := by
  obtain ⟨w,hw,adj,_⟩ := feasible_witness feas
  have pos := pos_of_mem_exts hw
  have e := ((selOf_eq_true lt).mp (adj _ _ ax)).1
  have f := ((selOf_eq_true lt).mp (adj _ _ by')).1
  have i := pos.2 _ _ ay
  have j := pos.2 _ _ bx
  exact ⟨pos.1.1 (by omega),pos.1.1 (by omega)⟩

theorem port_unique (tw : u.Twins D) (lo : ∀ x y, Covers lt x y → D x y)
    (hi : ∀ x y, D x y → lt x y) (feas : Feasible (coversB lt) S)
    (out : Bool) : Set.InjOn u.color ↑(ports u S out) := by
  have arc (a b) (h : S a b = true) := lo a b ((coversB_eq_true lt).mp (feas.1 _ _ h))
  intro a ha b hb eq
  obtain ⟨ha,x,hx,ax⟩ := mem_filter.mp ha
  obtain ⟨hb,y,hy,by'⟩ := mem_filter.mp hb
  have tx := tw a ha b hb eq x hx
  have ty := tw a ha b hb eq y hy
  cases out with
  | true =>
    exact (forced_pair feas ax by' (hi _ _ (ty.1.mpr (arc _ _ by')))
      (hi _ _ (tx.1.mp (arc _ _ ax)))).1
  | false =>
    exact (forced_pair feas ax by' (hi _ _ (tx.2.mp (arc _ _ ax)))
      (hi _ _ (ty.2.mpr (arc _ _ by')))).2

theorem port_bound [Fintype K] (term : t.Presents true D) (atCut : Below u t)
    (lo : ∀ x y, Covers lt x y → D x y) (hi : ∀ x y, D x y → lt x y)
    (feas : Feasible (coversB lt) S) (out : Bool) :
    (ports u S out).card ≤ Fintype.card K := by
  have inj := port_unique (atCut.context term.context).outside lo hi feas out
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

/-- The order is the reachability order of the supplied presentation. -/
theorem dag_ports [Fintype K] (term : t.Presents true D) (atCut : Below u t)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (feas : Feasible (coversB lt) S) (out : Bool) :
    (ports u S out).card ≤ Fintype.card K := by
  refine port_bound term atCut ?_ ?_ feas out
  · intro x y h
    exact gen_of_covers ⟨(reach x y).mp h.1,fun z xz zy =>
      h.2 z ((reach x z).mpr xz) ((reach z y).mpr zy)⟩
  · exact fun x y h => (reach x y).mpr (.single h)

theorem oriented_ports {k : ℕ} {v : Term V (Fin k)} {w : Term V (Hue (Fin k))}
    (term : v.Presents false (HasseAdj lt)) (atCut : Below w (orient lt v))
    (feas : Feasible (coversB lt) S) (out : Bool) :
    (ports w S out).card ≤ 4*k := by
  have dir := (orient_correct (lt := lt) term).1
  exact (port_bound dir atCut (fun _ _ h => h) (fun _ _ h => h.1) feas out).trans_eq
    (palette_card k)

end HasseJump.Clique
