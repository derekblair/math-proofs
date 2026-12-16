import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Labelling

/-!
# Shared definitions for `MixedHub43`

Common automorphism helpers, edge/fold lists, branch-coverage checks, and feasibility predicates
shared by the generated certificate/normalization modules and case-analysis modules of
`MixedHub43`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs

open RootedTree TreeChart MergedChart

/-- Swap the two children `15` and `16` of `7` in the merged tree. -/
def mSwap7 (i : ℕ) : ℕ := if i = 15 then 16 else if i = 16 then 15 else i

/-- Swap the two subtrees `8` and `9` inside branch `3` of the merged tree. -/
def mSwapC (i : ℕ) : ℕ :=
  match i with
  | 8 => 9 | 9 => 8 | 17 => 19 | 19 => 17 | 18 => 20 | 20 => 18 | _ => i

theorem isMAut_mSwap7 : SingleHubHex41.IsMAut mSwap7 := by decide +kernel
theorem isMAut_mSwapC : SingleHubHex41.IsMAut mSwapC := by decide +kernel

private theorem isMAut_opt {code k : ℕ} {f : ℕ → ℕ} (hf : SingleHubHex41.IsMAut f) :
    SingleHubHex41.IsMAut (optAut code k f) := by
  unfold optAut; split_ifs; exact hf; exact SingleHubHex41.isMAut_id

/-- `6`-bit merged-tree automorphism group (`64` elements) fixing `0`, `10`, branch `3`, and
preserving `{1, 2}` as a set. -/
def mAut (code : ℕ) : ℕ → ℕ :=
  optAut code 5 SingleHubHex41.mswap9 ∘
  optAut code 4 SingleHubHex41.mswap8 ∘
  optAut code 3 mSwapC ∘
  optAut code 2 mSwap7 ∘
  optAut code 1 SingleHubHex41.mswap5 ∘
  optAut code 0 SingleHubHex41.mswap12

theorem isMAut_mAut (code : ℕ) : SingleHubHex41.IsMAut (mAut code) :=
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap9) <|
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap8) <|
  SingleHubHex41.isMAut_comp (isMAut_opt isMAut_mSwapC) <|
  SingleHubHex41.isMAut_comp (isMAut_opt isMAut_mSwap7) <|
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap5) <|
  isMAut_opt SingleHubHex41.isMAut_mswap12

theorem mAut_fix10 (code : ℕ) : mAut code 10 = 10 := (isMAut_mAut code).2.1

/-- The `12` valid rim-fold parent pairs in the full tree. -/
def validFolds : List (ℕ × ℕ) :=
  [(10, 12), (10, 13), (11, 12), (11, 13),
   (14, 16), (14, 17), (15, 16), (15, 17),
   (18, 20), (18, 21), (19, 20), (19, 21)]

/-- The `8` valid rim-fold parent pairs outside branch `1` (used in `t = 3`). -/
def foldsBC : List (ℕ × ℕ) :=
  [(14, 16), (14, 17), (15, 16), (15, 17),
   (18, 20), (18, 21), (19, 20), (19, 21)]

/-- The `8` valid rim-fold parent pairs in the merged tree (excluding vertex `10`). -/
def validMFolds : List (ℕ × ℕ) :=
  [(11, 12), (11, 13), (14, 15), (14, 16), (17, 19), (17, 20), (18, 19), (18, 20)]

/-- All `61` eligible extra horizontal edges for `t = 3` (`h4 = 14`, `h5 = 18`, fixed `(10, 14)`,
excluding non-sibling edges inside branch `1`). -/
def allHorT3 : List (ℕ × ℕ) :=
  (parents.flatMap fun a => (parents.filter fun b => a < b).map (a, ·)).filter fun e =>
    e ≠ (10, 14) && !(e.1 < 12 && 12 ≤ e.2 && e.2 < 14)

/-- Ordered unordered-pair image under `σ`. -/
def normEdge (σ : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  let a := σ e.1; let b := σ e.2
  if a ≤ b then (a, b) else (b, a)

/-- Check that `σ` maps the edge set `src` bijectively onto `dst`. -/
def mapsEdgeSet (σ : ℕ → ℕ) (src dst : List (ℕ × ℕ)) : Bool :=
  (src.all fun e => dst.contains (normEdge σ e)) &&
  (dst.all fun d => src.any fun e => normEdge σ e == d)

/-- Degree-capacity feasibility on a full-tree chart. -/
def isFeas (near hor folds : List (ℕ × ℕ)) : Bool :=
  parents.all fun l => pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l

/-- Degree-capacity feasibility on a merged-tree chart. -/
def mIsFeas (near hor folds : List (ℕ × ℕ)) : Bool :=
  mparents.all fun l => pairDeg hor l + pairDeg folds l ≤ (if l = 10 then 1 else 2) + excessOf near l

/-- Branch bitmask (bit 0 = branch 1, bit 1 = branch 2, bit 2 = branch 3) of a merged-tree
layer-three label `u ∈ 10..20`. Label `10` lies in both branch `1` and branch `2`. -/
def mLabelMask (u : ℕ) : ℕ :=
  if u = 10 then 3
  else if u < 14 then 1
  else if u < 17 then 2
  else 4

/-- Bitmask of branches covered by hubs `h4, h5 ∈ 10..20` and horizontal edges `hor` in the
merged tree (`7` means all three branches are covered). -/
def mBranchCov (h4 h5 : ℕ) (hor : List (ℕ × ℕ)) : ℕ :=
  let base := mLabelMask h4 ||| mLabelMask h5
  hor.foldl (fun m e =>
    let m1 := if e.1 = h4 || e.1 = h5 then m ||| mLabelMask e.2 else m
    if e.2 = h4 || e.2 = h5 then m1 ||| mLabelMask e.1 else m1) base

/-- Rim labels `21..n-1` of a merged-tree chart adjacent to branch `3` (`17..20`). -/
def mBranchCRim (n : ℕ) (near hor folds : List (ℕ × ℕ)) : List ℕ :=
  let E := MergedChart.E near hor folds
  ((List.range (n - 21)).map (· + 21)).filter fun p =>
    [17, 18, 19, 20].any fun l => E.contains (l, p)

/-- Check that three folds do NOT cover all three branches `{1, 2, 3}`. -/
def notAllThreeBranches (f₁ f₂ f₃ : ℕ × ℕ) : Bool :=
  let b1 := anc f₁.1; let b2 := anc f₂.1; let b3 := anc f₃.1
  !(b1 != b2 && b1 != b3 && b2 != b3)

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs
