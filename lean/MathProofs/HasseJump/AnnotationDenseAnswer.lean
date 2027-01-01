import MathProofs.HasseJump.AnnotationDenseSpec
import MathProofs.HasseJump.DagOrder
import MathProofs.HasseJump.Relabel

/-! # Checking an optimum index and constructing the order from the tape

The input promise concerns syntax, names and palette coverage. On this
domain a cycle or an out-of-range numerical index gives the same
distinguished failure. Padding an index with high zeroes is harmless.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param Finset
open Binary (Word value)
open Slots.Syntax (Source)
open Slots.Syntax.Shortcut (matrix acyclic order Valid pts_matrix pts_acyclic
  matrix_rel)
noncomputable section

abbrev Answer := Bool × ℕ × Word × List ℕ

def failure : Answer := (false,0,[],[])

variable {k n : ℕ} [NeZero k] {M : CostModel}

def raw (q : Input k) : Source := (k,q.1,q.2.2)

def accept (q : Input k) (i : Word) :=
  acyclic (raw q) && !(BinaryIndex.leBits (ask q (maximum q) []) i)

def solve (x : Input k × Word) : Answer :=
  bif accept x.1 x.2 then
    (true,x.1.1 - 1 - maximum x.1,optimal (x.1,matrix (raw x.1),x.2))
  else failure

omit [NeZero k] in
theorem pts_raw : PTS M (raw (k := k)) :=
  (PTS.const k).pair (PTS.fst.pair PTS.snd.snd')

theorem pts_accept : PTS M fun x : Input k × Word => accept x.1 x.2 := by
  have q : PTS M fun x : Input k × Word => x.1 := PTS.fst
  have num := (q.pair ((q.comp pts_maximum).pair (PTS.const ([] : Word)))).comp pts_ask
  have le := ((num.pair PTS.snd).comp Binary.pts_scan).snd'.snd'
  exact ((q.comp pts_raw).comp pts_acyclic).and' le.not'

theorem pts_solve : PTS M (solve (k := k)) := by
  have q : PTS M fun x : Input k × Word => x.1 := PTS.fst
  have p := (q.comp pts_raw).comp pts_matrix
  have jumps := (q.fst'.sub (PTS.const 1)).sub (q.comp pts_maximum)
  have out := (q.pair (p.pair PTS.snd)).comp pts_optimal
  exact PTS.cond' pts_accept ((PTS.const true).pair (jumps.pair out)) (PTS.const failure)

variable {t : Term (Fin n) (Fin k)} {ks : List (Fin k)}

theorem cycle (valid : t.Valid) (full : ∀ x, x ∈ t.verts)
    (bad : ∃ x, Relation.TransGen (t.edge true) x x) (ks : List (Fin k)) (i : Word) :
    solve (input ks t,i) = failure := by
  obtain ⟨x,hx⟩ := bad
  have h : acyclic (raw (input ks t)) = false :=
    Bool.eq_false_iff.mpr fun yes => (Slots.Syntax.Shortcut.acyclic_iff valid full).mp yes x hx
  simp only [solve,accept,h,Bool.false_and,Bool.cond_false]

def total (ks : List (Fin k)) (h : Valid t) :=
  (Counter.family (V := Fin (order h).code.N) ks t (order h).code.rel []
    (maxBumps (R := (order h).code.rel) univ)).card

theorem accept_iff (all : ∀ i, i ∈ ks) (h : Valid t) (i : Word) :
    accept (input ks t) i = true ↔ value i < total ks h := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  have term : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  have reach := matrix_rel h.parsed h.full
  have ok : acyclic (raw (input ks t)) = true := (Slots.Syntax.Shortcut.acyclic_iff h.parsed h.full).mpr h.dag
  have best := (first_optimum (p := order h) all term reach).1
  have exactCount : value (ask (input ks t) (maximum (input ks t)) []) = total ks h := by
    rw [ask_value all h.parsed h.full]
    refine (congrArg (count ks t []) best).trans ?_
    exact count_eq (V := Fin (order h).code.N) (lt := (order h).code.rel) term reach all [] _
  rw [accept,ok,Bool.true_and,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    BinaryIndex.leBits_iff,exactCount,not_le]

theorem reject (all : ∀ i, i ∈ ks) (h : Valid t) (i : Word) (hi : total ks h ≤ value i) :
    solve (input ks t,i) = failure := by
  have bad := Bool.eq_false_iff.mpr (mt (accept_iff all h i).mp (not_lt.mpr hi))
  simp only [solve,bad,Bool.cond_false]

theorem solve_spec (all : ∀ i, i ∈ ks) (h : Valid t) (i : Word) (hi : value i < total ks h) :
    let q := input ks t
    let out := solve (q,i)
    out.1 = true ∧ out.2.1 = jumpNumber (order h) ∧
      value (rank (q,maximum q,out.2.2.1)) = value i ∧
      ∃ w ∈ minJumpExts (R := (order h).code.rel) univ, out.2.2.2 = w.map Fin.val ∧
        Slots.Machine.relation n out.2.2.1 = selOf (order h).code.rel (posUnder w) := by
  have term : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  have reach := matrix_rel h.parsed h.full
  have best := (first_optimum (p := order h) all term reach).1
  have ans := optimal_spec (p := order h) all term reach i hi
  simp only [solve,(accept_iff all h i).mpr hi,Bool.cond_true]
  exact ⟨trivial,congrArg (fun b => n-1-b) best,ans⟩

omit [NeZero k] in
theorem zero_valid (all : ∀ i, i ∈ ks) (h : Valid t) : 0 < total ks h := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  have term : t.Presents true (t.edge true) := ⟨h.parsed,h.full,fun _ _ => Iff.rfl⟩
  have reach : ∀ x y, (order h).code.rel x y ↔ Relation.TransGen (t.edge true) x y :=
    matrix_rel h.parsed h.full
  refine lt_of_lt_of_eq ?_ (Counter.count_eq (V := Fin (order h).code.N) term reach all []
    (maxBumps (R := (order h).code.rel) univ))
  exact (Counter.positive (V := Fin (order h).code.N) term reach all _).mpr
    (exists_feasible_of_maxBumps (lt := (order h).code.rel))

end
end HasseJump.Clique.Verifier.Sparse.Dense
