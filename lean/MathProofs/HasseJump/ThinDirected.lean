import MathProofs.HasseJump.ThinTime
import MathProofs.HasseJump.DagQueries

/-! # Omitting the order matrix in the directed case

The directed tape determines every entry of the omitted matrix.
The corresponding claim for an undirected tape would be false.
-/

namespace HasseJump.Thin
open HasseTreedepth Param Clique Relation Finset
open Clique.Slots.Syntax

private theorem paths {P : Poset} {k : ℕ} {t : Term (Fin P.code.N) (Fin k)}
    (h : t.Presents true (Covers P.code.rel)) (x y : Fin P.code.N) :
    TransGen (t.edge true) x y ↔ P.code.rel x y := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  constructor
  · intro walk
    induction walk using TransGen.trans_induction_on with
    | single e => exact ((h.2.2 _ _).mp e).1
    | trans _ _ ih₁ ih₂ => exact trans_of P.code.rel ih₁ ih₂
  · intro xy
    have walk := transGen_covers xy
    clear xy
    induction walk using TransGen.trans_induction_on with
    | single e => exact .single ((h.2.2 _ _).mpr e)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A valid directed linear presentation of a height-two order, with a
different code from the paired input of the two-mode theorem. -/
structure Directed where
  problem : Thin.Query true

namespace Directed

def data (x : Directed) : Source :=
  (x.problem.val.2.1,x.problem.val.1.val.code.N,x.problem.val.2.2)

theorem reconstruct (x : Directed) :
    ∃ t : Term (Fin x.problem.val.1.val.code.N) (Fin x.problem.val.2.1),
      ∃ h : Shortcut.Valid t, x.data = Slots.Syntax.source t ∧
        Shortcut.order h = x.problem.val.1.val := by
  obtain ⟨t,_,tape,pres⟩ := x.problem.property
  let P := x.problem.val.1.val
  have cov : t.Presents true (Covers P.code.rel) := pres
  have reach := paths (P := P) cov
  have h : Shortcut.Valid t :=
    ⟨cov.1,cov.2.1,fun i w => P.isPoset.irrefl i ((reach i i).mp w)⟩
  refine ⟨t,h,?_,?_⟩
  · rw [data,tape] <;> rfl
  · have eq : (Shortcut.matrix (Slots.Syntax.source t)).lt = P.code.lt := by
      funext i j
      exact Bool.eq_iff_iff.mpr ((Shortcut.matrix_rel h.parsed h.full i j).trans (reach i j))
    exact Poset.code_injective (congrArg (PosetCode.mk P.code.N) eq)

theorem matrix_eq (x : Directed) : Shortcut.matrix x.data = x.problem.val.1.val.code := by
  obtain ⟨t,h,e,g⟩ := x.reconstruct
  rw [e]
  exact congrArg Poset.code g

theorem data_injective : Function.Injective data := by
  rintro ⟨x⟩ ⟨y⟩ eq
  have orderEq := (matrix_eq ⟨x⟩).symm.trans
    ((congrArg Shortcut.matrix eq).trans (matrix_eq ⟨y⟩))
  have palette := congrArg Prod.fst eq
  have pair : x.val.2 = y.val.2 :=
    Prod.ext palette (congrArg (fun s : Source => s.2.2) eq)
  have first : x.val.1 = y.val.1 := Subtype.ext (Poset.code_injective orderEq)
  exact congrArg Directed.mk (Subtype.ext (Prod.ext first pair))

instance : Code Directed := Code.via data data_injective

theorem pts_mk {M : CostModel} : PTS M Directed.mk := by
  have p : PTS M fun x : Thin.Query true => (x.val.1.val.code,x.val.2) :=
    PTS.ident.recode fun _ => rfl
  exact (p.snd'.fst'.pair ((p.fst'.comp pts_N).pair p.snd'.snd')).recode fun _ => rfl

theorem pts_problem {M : CostModel} : PTS M problem := by
  have z : PTS M data := PTS.ident.recode (g := data) fun _ => rfl
  have mat : PTS M fun x : Directed => x.problem.val.1.val.code :=
    (z.comp Shortcut.pts_matrix).of_eq fun x => x.matrix_eq.symm
  exact (mat.pair (z.fst'.pair z.snd'.snd')).recode fun _ => rfl

theorem report_value (x : Directed) : (Shortcut.report x.data).2 = value x.problem := by
  obtain ⟨t,h,e,g⟩ := x.reconstruct
  rw [e,(Shortcut.report_eq h).2,g] <;> rfl

theorem first_optimal (x : Directed) :
    ∃ w ∈ minJumpExts (R := x.problem.val.1.val.code.rel) univ,
      Shortcut.firstList x.data = w.map Fin.val := by
  obtain ⟨t,h,e,g⟩ := x.reconstruct
  let optimalList (p : Poset) (l : List ℕ) :=
    ∃ w ∈ minJumpExts (R := p.code.rel) univ, l = w.map Fin.val
  have ok : optimalList (Shortcut.order h) (Shortcut.firstList (Slots.Syntax.source t)) :=
    Shortcut.first_correct h
  rw [g] at ok
  rw [e]
  exact ok

end Directed
end HasseJump.Thin
