import MathProofs.HasseJump.ThinPathCost
import MathProofs.HasseJump.ThinDirectedTime

/-! # Matrix, path and expression lower bounds from a single premise

A certificate can be used by the target solver. Only the numbered
order matters for the correctness and size of its reply.
-/

namespace HasseJump.Thin
open HasseTreedepth Param SixCycle Finset

variable {M : CostModel} {A : Type} [Code A]

def WidthExcluded (M : CostModel) (order : A → ShortOrder) (measure param : A → ℕ) : Prop :=
  (¬ BinaryTime M (fun y => jumpValue (order y)) measure param) ∧
    ∀ solve : A → List ℕ,
      (∀ y, ∃ l ∈ minJumpExts (R := (order y).val.code.rel) univ, solve y = l.map Fin.val) →
      ¬ BinaryTime M solve measure param

theorem width_lower {make : Grid → A} {order : A → ShortOrder} {measure param : A → ℕ}
    (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q)
    (pre : PTS M make) (same : ∀ x, order (make x) = x.build.reduce)
    (sz : PolyIn (fun x => measure (make x) + 1) Grid.size)
    (small : ∀ x, param (make x) ≤ 8*x.q+7) : WidthExcluded M order measure param := by
  constructor
  · refine exclude_call make hard sz small ?_
    intro t run
    exact Grid.runs_value_on pre (fun x => congrArg jumpValue (same x)) run
  · intro solve ok
    refine exclude_call make hard sz small ?_
    intro t run
    refine Grid.runs_order_on pre ?_ run
    intro x
    have h := ok (make x)
    rw [same] at h
    exact h

def vertexCount (y : ShortOrder) := y.val.code.N

noncomputable def treeParam (y : ShortOrder) := treewidth (HasseAdj y.val.code.rel)

noncomputable def pathParam (y : ShortOrder) := pathwidth (HasseAdj y.val.code.rel)

/-- No expression, decomposition or width bound is present in a plain query. -/
theorem plain_lower (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q) :
    WidthExcluded M id vertexCount treeParam ∧ WidthExcluded M id vertexCount pathParam := by
  have sz : PolyIn (fun x : Grid => vertexCount x.build.reduce + 1) Grid.size :=
    ⟨7,4,Grid.vertices_le⟩
  exact ⟨width_lower hard Grid.pts_plain (fun _ => rfl) sz
      (fun x => x.target_width.trans (by omega)),
    width_lower hard Grid.pts_plain (fun _ => rfl) sz
      (fun x => x.target_pathwidth.trans (by omega))⟩

def pathOrder (z : WithPath) : ShortOrder := z.val.1

def supplied (z : WithPath) := PathBags.width z.val.2

theorem path_parameter (z : WithPath) : pathParam (pathOrder z) ≤ supplied z :=
  Nat.sInf_le (s := {k | PathwidthLE (HasseAdj z.val.1.val.code.rel) k}) z.property.path

/-- The polynomial factor can include every node of the supplied bag list.
The parameter may be the measured width of that particular list. -/
theorem supplied_lower (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q) :
    WidthExcluded M pathOrder csize supplied ∧
    WidthExcluded M pathOrder csize (fun z => pathParam (pathOrder z)) ∧
    WidthExcluded M pathOrder csize (fun z => treeParam (pathOrder z)) := by
  have bound (x : Grid) : supplied x.withPath ≤ 8*x.q+7 :=
    x.bags_width.trans (by omega)
  exact ⟨width_lower hard Grid.pts_withPath (fun _ => rfl) Grid.path_size bound,
    width_lower hard Grid.pts_withPath (fun _ => rfl) Grid.path_size
      (fun x => (path_parameter x.withPath).trans (bound x)),
    width_lower hard Grid.pts_withPath (fun _ => rfl) Grid.path_size
      (fun x => x.target_width.trans (by omega))⟩

/-- The same hypothesis covers feedback number, both jump outputs,
and the linear-expression inputs. In particular it supplies the premise
of SixCycle.binary_lower. -/
theorem common_lower (hard : ¬ BinaryTime M Grid.answer Grid.size Grid.q) :
    (¬ BinaryTime M feedback Instance.n Instance.sourceWidth) ∧
    (¬ BinaryTime M feedback Instance.n graphPath) ∧
    WidthExcluded M id vertexCount treeParam ∧
    WidthExcluded M id vertexCount pathParam ∧
    WidthExcluded M pathOrder csize supplied ∧
    (∀ d, Excluded M (volume (d := d)) width ∧ Excluded M (csize (α := Query d)) width) ∧
    Directed.Excluded M Directed.volume ∧ Directed.Excluded M csize := by
  obtain ⟨tree,path⟩ := feedback_lower hard
  obtain ⟨plainTree,plainPath⟩ := plain_lower hard
  exact ⟨tree,path,plainTree,plainPath,(supplied_lower hard).1,
    Thin.binary_lower hard,Directed.binary_lower hard⟩

end HasseJump.Thin
