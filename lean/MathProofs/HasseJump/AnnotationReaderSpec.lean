import MathProofs.HasseJump.AnnotationReaderQuery

/-! # Transport from numerical queries to selection counts and orders

Agreement with the fixed-palette program needs only the directory laws.
The semantic results use a covering colour list and a valid full term.
The path order in these results is computed from that term.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open HasseTreedepth Finset
open Binary (Word value)
open Slots.Syntax.Shortcut (order Valid matrix_rel)

variable {k n : ℕ} [NeZero k] {b : Book}

theorem columns_eq (bk : Good k b) (q : Dense.Input k) (w : Word) (js : List ℕ) :
    columns ((b,data q),w,js) = Dense.columns q w js := by
  change (js.map fun j => ask (b,data q) j w) = js.map fun j => Dense.ask q j w
  exact congrArg (fun f : ℕ → Word => js.map f) (funext fun j => ask_eq bk q j w)

theorem index_eq (bk : Good k b) (q : Dense.Input k) (j : ℕ) :
    index (b,data q) j = Dense.index q j := by
  have e : ask (b,data q) j = Dense.ask q j := funext (ask_eq bk q j)
  rw [index,e] <;> rfl

theorem rank_eq (bk : Good k b) (q : Dense.Input k) (j : ℕ) (z : Word) :
    rank ((b,data q),j,z) = Dense.rank (q,j,z) := by
  dsimp only [rank,Dense.rank]
  rw [index_eq bk] <;> rfl

theorem seek_eq (bk : Good k b) (q : Dense.Input k) (j : ℕ) (i : Word) :
    seek ((b,data q),j,i) =
      Dense.seek (q,j,Slots.Syntax.Shortcut.matrix (Dense.raw q),i) := by
  dsimp only [seek,Dense.seek]
  rw [index_eq bk] <;> rfl

theorem maximum_eq (bk : Good k b) (q : Dense.Input k) :
    maximum (b,data q) = Dense.maximum q := by
  unfold maximum Dense.maximum
  rw [columns_eq bk] <;> rfl

theorem accept_eq (bk : Good k b) (q : Dense.Input k) (i : Word) :
    accept ((b,data q),i) = Dense.accept q i := by
  dsimp only [accept,Dense.accept]
  rw [maximum_eq bk,ask_eq bk] <;> rfl

theorem solve_eq (bk : Good k b) (q : Dense.Input k) (i : Word) :
    solve ((b,data q),i) = Dense.solve (q,i) := by
  dsimp only [solve,Dense.solve]
  rw [accept_eq bk,maximum_eq bk,seek_eq bk] <;> rfl

variable {ks : List (Fin k)} {t : Term (Fin n) (Fin k)}

theorem histogram (bk : Good k b) (all : ∀ i, i ∈ ks) (h : Valid t)
    (w : Word) (js : List ℕ) :
    (columns ((b,data (Dense.input ks t)),w,js)).map value =
      js.map fun j => (Counter.family (V := Fin (order h).code.N) ks t (order h).code.rel w j).card := by
  have term : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  rw [columns_eq bk]
  exact Dense.histogram (p := order h) all term (matrix_rel h.parsed h.full) w js

theorem round_trips (bk : Good k b) (all : ∀ i, i ∈ ks) (h : Valid t) (j : ℕ) :
    let q := (b,data (Dense.input ks t))
    let s := Counter.family (V := Fin (order h).code.N) ks t (order h).code.rel [] j
    let rel := Slots.Machine.relation n
    (∀ z : Word, rel z ∈ s →
      let i := rank (q,j,z)
      value i < s.card ∧ rel (seek (q,j,i)).1 = rel z) ∧
    ∀ i : Word, value i < s.card →
      let out := seek (q,j,i)
      rel out.1 ∈ s ∧ value (rank (q,j,out.1)) = value i ∧
        ∃ w ∈ exts (order h).code.rel univ, out.2 = w.map Fin.val ∧
          ∀ x y, rel out.1 x y = true →
            selOf (order h).code.rel (posUnder w) x y = true := by
  have term : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  simp only [rank_eq bk,seek_eq bk]
  exact Dense.round_trips (p := order h) all term (matrix_rel h.parsed h.full) j

theorem cycle (bk : Good k b) (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (bad : ∃ x, Relation.TransGen (t.edge true) x x) (ks : List (Fin k)) (i : Word) :
    solve ((b,data (Dense.input ks t)),i) = failure :=
  (solve_eq bk _ _).trans (Dense.cycle valid full bad ks i)

theorem reject (bk : Good k b) (all : ∀ i, i ∈ ks) (h : Valid t) (i : Word)
    (hi : total ks h ≤ value i) : solve ((b,data (Dense.input ks t)),i) = failure :=
  (solve_eq bk _ _).trans (Dense.reject all h i hi)

theorem solve_spec (bk : Good k b) (all : ∀ i, i ∈ ks) (h : Valid t) (i : Word)
    (hi : value i < total ks h) :
    let q := (b,data (Dense.input ks t))
    let out := solve (q,i)
    out.1 = true ∧ out.2.1 = jumpNumber (order h) ∧
      value (rank (q,maximum q,out.2.2.1)) = value i ∧
      ∃ w ∈ minJumpExts (R := (order h).code.rel) univ, out.2.2.2 = w.map Fin.val ∧
        Slots.Machine.relation n out.2.2.1 = selOf (order h).code.rel (posUnder w) := by
  simp only [solve_eq bk,rank_eq bk,maximum_eq bk]
  exact Dense.solve_spec all h i hi

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
