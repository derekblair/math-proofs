import MathProofs.HasseJump.Selection

/-! # Testing a proposed selection by closed vertex sets

The test uses only the input arcs and the proposed selection. In particular
it needs neither a supplied order matrix nor a separate rank at each vertex.
-/

namespace HasseJump.Clique.Verifier
open Finset Relation HasseTreedepth

variable {V : Type}

/-- Every forward-closed set containing the start contains the end. -/
def CutPath (R : V → V → Prop) (x y : V) : Prop :=
  ∀ U : V → Prop, U x → (∀ a b, R a b → U a → U b) → U y

def StrictPath (D : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ CutPath D x y

/-- Reversing the selected covers must leave each unselected cover
without a return path. The original arcs, including shortcuts, stay in place. -/
def Sound (D : V → V → Prop) (S : V → V → Bool) : Prop :=
  (∀ x y, S x y = true → Covers (StrictPath D) x y) ∧ OutOk S ∧ InOk S ∧
    ∀ x y, Covers (StrictPath D) x y → S x y = false →
      ¬ CutPath (fun a b => D a b ∨ S b a = true) y x

theorem cutPath_iff {R : V → V → Prop} {x y : V} :
    CutPath R x y ↔ x = y ∨ TransGen R x y := by
  constructor
  · intro h
    apply h (fun z => x = z ∨ TransGen R x z) (Or.inl rfl)
    rintro a b e (rfl | p)
    · exact Or.inr (.single e)
    · exact Or.inr (p.tail e)
  · rintro (rfl | p)
    · exact fun _ hx _ => hx
    · intro U hx closed
      induction p with
      | single e => exact closed _ _ e hx
      | tail _ e ih => exact closed _ _ e ih

variable {D : V → V → Prop} {S : V → V → Bool} {lt : V → V → Prop}

theorem strictPath_eq [IsStrictOrder V lt] (reach : ∀ x y, lt x y ↔ TransGen D x y) :
    StrictPath D = lt := by
  funext x y
  apply propext
  rw [StrictPath,cutPath_iff,← reach x y]
  refine ⟨fun h => h.2.resolve_left h.1,fun h => ⟨?_,Or.inr h⟩⟩
  intro e
  subst y
  exact irrefl_of lt x h

variable [Fintype V] [DecidableRel lt] [IsStrictOrder V lt]

private theorem label_mono {f : V → ℕ} (lab : LabelOk (coversB lt) S f)
    (x y : V) (xy : lt x y) : f x ≤ f y := by
  have step (a b : V) (ab : Covers lt a b) : f a ≤ f b := by
    have h := lab a b ((coversB_eq_true lt).mpr ab)
    cases e : S a b with
    | false => exact (h.2 e).le
    | true => exact (h.1 e).le
  have chain := transGen_covers xy
  clear xy
  induction chain using TransGen.trans_induction_on with
  | single e => exact step _ _ e
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In the augmented graph, predecessor sets agree along selected covers
and grow strictly along the others. Their cardinalities supply the labels. -/
theorem sound_iff (reach : ∀ x y, lt x y ↔ TransGen D x y) :
    Sound D S ↔ Feasible (coversB lt) S := by
  classical
  unfold Sound
  rw [strictPath_eq reach]
  let R := fun a b => D a b ∨ S b a = true
  have advance (x y : V) (xy : lt x y) : CutPath R x y := by
    have p : CutPath D x y := cutPath_iff.mpr (Or.inr ((reach x y).mp xy))
    exact fun U hx closed => p U hx (fun a b e => closed a b (Or.inl e))
  constructor
  · rintro ⟨sub,ho,hi,separate⟩
    let pred := fun y => univ.filter fun z => CutPath R z y
    have mem (z y : V) : z ∈ pred y ↔ CutPath R z y := by simp [pred]
    have incl (x y : V) (p : CutPath R x y) : pred x ⊆ pred y := by
      intro z hz
      exact (mem z y).mpr fun U hU closed => p U ((mem z x).mp hz U hU closed) closed
    refine ⟨fun x y e => (coversB_eq_true lt).mpr (sub x y e),ho,hi,fun x => (pred x).card,?_⟩
    intro x y h
    have edge := (coversB_eq_true lt).mp h
    have fwd := incl x y (advance x y edge.1)
    constructor
    · intro e
      have back : CutPath R y x := fun _ hy closed => closed y x (Or.inr e) hy
      exact le_antisymm (card_le_card fwd) (card_le_card (incl y x back))
    · intro e
      have self : y ∈ pred y := (mem y y).mpr (fun _ hy _ => hy)
      exact card_lt_card ⟨fwd,fun rev => separate x y edge e ((mem y x).mp (rev self))⟩
  · rintro ⟨sub,ho,hi,f,lab⟩
    refine ⟨fun x y e => (coversB_eq_true lt).mp (sub x y e),ho,hi,?_⟩
    intro x y edge e back
    have mono : ∀ a b, R a b → f a ≤ f b := by
      rintro a b (d | s)
      · exact label_mono lab a b ((reach a b).mpr (.single d))
      · exact ((lab b a (sub b a s)).1 s).symm.le
    have hyx : f y ≤ f x :=
      back (fun z => f y ≤ f z) le_rfl (fun a b ab ha => ha.trans (mono a b ab))
    exact not_lt_of_ge hyx ((lab x y ((coversB_eq_true lt).mpr edge)).2 e)

end HasseJump.Clique.Verifier
