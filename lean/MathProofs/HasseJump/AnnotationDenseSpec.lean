import MathProofs.HasseJump.AnnotationDenseMatrix

/-! # What the fixed-palette machines return

The input has no advice about the particular term. A single program
per positive palette size handles all vertex counts and all listings
of that palette. In particular the word order may include repetitions.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param Finset
open Binary (Word value)

variable {k n : ℕ} [NeZero k] {ks : List (Fin k)} {u : Term (Fin n) (Fin k)}

theorem rank_eq (all : ∀ i, i ∈ ks) (valid : u.Valid) (full : ∀ x, x ∈ u.verts)
    (j : ℕ) (b : Word) :
    rank (input ks u,j,b) = Routes.rank (Circuit.prepare ks u,j,Routes.input ks u,b) := by
  dsimp only [rank,Routes.rank]
  rw [index_eq all valid full] <;> rfl

theorem seek_eq (all : ∀ i, i ∈ ks) (valid : u.Valid) (full : ∀ x, x ∈ u.verts)
    (j : ℕ) (p : PosetCode) (i : Word) :
    seek (input ks u,j,p,i) = Routes.seek (Circuit.prepare ks u,j,Routes.input ks u,p,i) := by
  dsimp only [seek,Routes.seek]
  rw [index_eq all valid full] <;> rfl

theorem maximum_eq (all : ∀ i, i ∈ ks) (valid : u.Valid) (full : ∀ x, x ∈ u.verts) :
    maximum (input ks u) = Routes.maximum (Circuit.prepare ks u) n := by
  unfold maximum Routes.maximum
  rw [columns_eq all valid full] <;> rfl

variable {p : Poset} {t : Term (Fin p.code.N) (Fin k)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

theorem histogram (all : ∀ i, i ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (w : Word) (js : List ℕ) :
    (columns (input ks t) w js).map value =
      js.map fun j => (Counter.family ks t p.code.rel w j).card := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  rw [columns_eq all term.1 term.2.1]
  exact Circuit.columns_spec term reach all w js

theorem round_trips (all : ∀ i, i ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (j : ℕ) :
    let q := input ks t
    let s := Counter.family ks t p.code.rel [] j
    let rel := Slots.Machine.relation p.code.N
    (∀ b : Word, rel b ∈ s →
      let i := rank (q,j,b)
      value i < s.card ∧ rel (seek (q,j,p.code,i)).1 = rel b) ∧
    ∀ i : Word, value i < s.card →
      let out := seek (q,j,p.code,i)
      rel out.1 ∈ s ∧ value (rank (q,j,out.1)) = value i ∧
        ∃ w ∈ exts p.code.rel univ, out.2 = w.map Fin.val ∧
          ∀ x y, rel out.1 x y = true → selOf p.code.rel (posUnder w) x y = true := by
  simp only [rank_eq all term.1 term.2.1,seek_eq all term.1 term.2.1]
  exact Routes.sizes (p := p) all term reach j

theorem optimal_spec (all : ∀ i, i ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (i : Word)
    (hi : value i < (Counter.family ks t p.code.rel []
      (maxBumps (R := p.code.rel) univ)).card) :
    let q := input ks t
    let out := optimal (q,p.code,i)
    value (rank (q,maximum q,out.1)) = value i ∧
      ∃ w ∈ minJumpExts (R := p.code.rel) univ, out.2 = w.map Fin.val ∧
        Slots.Machine.relation p.code.N out.1 = selOf p.code.rel (posUnder w) := by
  simp only [optimal,rank_eq all term.1 term.2.1,seek_eq all term.1 term.2.1,
    maximum_eq all term.1 term.2.1]
  exact Routes.optimal_spec (p := p) all term reach i hi

/-- Index zero always exists, including for the order on no vertices. -/
theorem first_optimum (all : ∀ i, i ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) :
    let q := input ks t
    let out := optimal (q,p.code,[])
    maximum q = maxBumps (R := p.code.rel) univ ∧
      ∃ w ∈ minJumpExts (R := p.code.rel) univ, out.2 = w.map Fin.val ∧
        Slots.Machine.relation p.code.N out.1 = selOf p.code.rel (posUnder w) := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have pos := (Counter.positive term reach all _).mpr
    (exists_feasible_of_maxBumps (lt := p.code.rel))
  rw [Counter.count_eq term reach all] at pos
  exact ⟨(maximum_eq all term.1 term.2.1).trans (Routes.maximum_eq (p := p) all term reach),
    (optimal_spec (p := p) all term reach [] pos).2⟩

theorem fixed_palette (M : CostModel) (k : ℕ) [NeZero k] :
    (PTS M fun x : Input k × Word × List ℕ => columns x.1 x.2.1 x.2.2) ∧
    PTS M (rank (k := k)) ∧ PTS M (seek (k := k)) ∧ PTS M (optimal (k := k)) :=
  ⟨pts_columns,pts_rank,pts_seek,pts_optimal⟩

end HasseJump.Clique.Verifier.Sparse.Dense
