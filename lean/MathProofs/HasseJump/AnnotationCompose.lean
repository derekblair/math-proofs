import MathProofs.HasseJump.AnnotationLiterals

/-! # Fibre sums and Cartesian products of compiled ledgers -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded
noncomputable section

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {a : Ledger A} {b : Ledger B} {s : Writer A} {t : Writer B}

def gather (a : Ledger A) (g : A → B) (i : A → Builder.Names) (u : B) : RowLine :=
  mark [] (a.layout.flatMap fun x => wire (i x).1 (decide (g x = u)))

def transfer (a : Ledger A) (g : A → B) (s : Writer A) : Writer B :=
  fun o p =>
    let child := s o p
    emit child.1 (gather a g child.2) (a.map g).layout

theorem Works.transfer (h : Works a s) (g : A → B) :
    Works (a.map g) (Circuit.transfer a g s) := by
  refine ⟨h.dom.map g,?_⟩
  intro w o p base
  obtain ⟨keep,cells⟩ := h.run w o p base
  have start := base.trans keep
  have lines (u : B) (_ : u ∈ (a.map g).layout) :
      Denotes (strip w (s o p).1) (resolve w (gather a g (s o p).2 u))
        ((a.map g).coeff (w.drop o) u) := by
    rw [gather,resolve_mark,allows_empty,Bool.cond_true,Ledger.coeff,Ledger.eval_map]
    simpa only [decide_eq_true_eq] using
      read_sum h.dom start (w.drop o) (s o p).2 cells (fun x => decide (g x = u))
  obtain ⟨extn,rows⟩ := emit_spec start (a.map g).layout (gather a g (s o p).2)
    ((a.map g).coeff (w.drop o)) lines
  exact ⟨keep.trans extn,rows⟩

def crossLine (i : A → Builder.Names) (j : B → Builder.Names) (u : A × B) : RowLine :=
  mark [] [((i u.1).1,(j u.2).1)]

def cross (a : Ledger A) (b : Ledger B) (s : Writer A) (t : Writer B) : Writer (A × B) :=
  fun o p =>
    let l := s o p
    let r := t (o+a.width) l.1
    emit r.1 (crossLine l.2 r.2) (a.prod b).layout

theorem Works.cross (h : Works a s) (k : Works b t) :
    Works (a.prod b) (Circuit.cross a b s t) := by
  refine ⟨h.dom.prod k.dom,?_⟩
  intro w o p base
  let l := s o p
  let r := t (o+a.width) l.1
  obtain ⟨left,xs⟩ := h.run w o p base
  obtain ⟨right,ys⟩ := k.run w (o+a.width) l.1 (base.trans left)
  have both := left.trans right
  have lines (u : A × B) (hu : u ∈ (a.prod b).layout) :
      Denotes (strip w r.1) (resolve w (crossLine l.2 r.2 u))
        ((a.prod b).coeff (w.drop o) u) := by
    obtain ⟨x,y⟩ := (Ledger.prod_layout a b u).mp hu
    rw [crossLine,resolve_mark,allows_empty,Bool.cond_true,Ledger.coeff_prod,
      List.drop_drop,Nat.cast_mul]
    exact Builder.product ((xs u.1 x).keep right).1 (ys u.2 y).1
  obtain ⟨extn,rows⟩ := emit_spec (base.trans both) (a.prod b).layout (crossLine l.2 r.2)
    ((a.prod b).coeff (w.drop o)) lines
  exact ⟨both.trans extn,rows⟩

end
end HasseJump.Clique.Verifier.Sparse.Circuit
