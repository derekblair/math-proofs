import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Cert16
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15.Defs

/-!
# Canonical root configurations for Markström's `n ∈ {16, 17}` minimal-counterexample cases (PR #140)

Computable edge and non-edge list generators for the five high-vertex-count regimes
`h ∈ {0, 1, 2, 3, 4}` at orders `n = 16` and `n = 17`, used by the kernel-checked `{C₄, C₈, C₁₆}`-free
refutation certificates in `Markstrom17/Certs*.lean` and matched to minimal counterexamples in
`Markstrom17.lean`:

* `m17EdgesH0 c`, `m17NonEdgesH0 c` (`c ∈ {0..6}`): cubic `n = 16` (`h = 0`), split into triangle
  root (`c = 0, 1`) and globally triangle-free root (`c = 2..6`);
* `m17EdgesH1 D t sub`: single high vertex (`h = 1`), extending `Royle15.ddEdgesH1 D t` by
  canonical `N₃`-branch edges for `n = 17, D = 4` (`sub > 0`);
* `m17High2 D0 t0 mode`: second high-vertex index for `B₂(0)`-anchored `h = 2` (`mode ∈ {0, 1, 2}`),
  reusing `Royle15.ddEdgesH1 D0 t0` with no extra non-edges;
* `m17EdgesH3 eM D0 D1 D2 sub`, `m17NonEdgesH3 sub`: three high vertices (`h = 3`), reusing
  `Royle15.ddEdgesH3` and refining `(n = 17, eM = 0, D = (4, 4, 4))` by `N(0)` matching (`sub ∈ {1..4}`);
* `m17EdgesH4 pos5`, `m17ExH4 pos5`: four high vertices (`h = 4`, unique `C₄`-free 4-edge doubling
  graph = paw on `{0, 1, 2, 3}`, with `pos5 = 4` for `n = 16` and `pos5 ∈ {0, 1, 3}` for `n = 17`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17

open MathProofs.ErdosGyarfas.DiameterFour.Completion
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15

/-- Initial edges for `n = 16, h = 0` (`c = 0, 1`: triangle `0-1-2`; `c = 2..6`: triangle-free). -/
def m17EdgesH0 (c : ℕ) : List (ℕ × ℕ) :=
  match c with
  | 0 => ddEdgesH0 1 ++ [(4, 6), (4, 8)]
  | 1 => ddEdgesH0 1 ++ [(4, 8), (4, 9)]
  | 2 => ddEdgesH0 0 ++ [(4, 6), (4, 8)]
  | 3 => ddEdgesH0 0 ++ [(4, 6), (4, 10)]
  | 4 => ddEdgesH0 0 ++ [(4, 10), (4, 11), (5, 6), (5, 8)]
  | 5 => ddEdgesH0 0 ++ [(4, 10), (4, 11), (5, 6), (5, 12)]
  | 6 => ddEdgesH0 0 ++ [(4, 10), (4, 11), (5, 12), (5, 13)]
  | _ => []

/-- Initial non-edges for `n = 16, h = 0` (triangle-free pairs in `c = 2..6`). -/
def m17NonEdgesH0 (c : ℕ) : List (ℕ × ℕ) :=
  if 2 ≤ c then [(1, 2), (1, 3), (2, 3), (4, 5), (6, 7), (8, 9)] else []

/-- Extra edges beyond `B₂(0)` (`ddEdgesH1 D t`) for `h = 1` (`sub = 0` for `D ≥ 5`; `sub > 0`
for `n = 17, D = 4`). -/
def m17ExtraEdgesH1 (t sub : ℕ) : List (ℕ × ℕ) :=
  match t, sub with
  | 0, 1 => [(5, 6), (5, 7)]
  | 0, 2 => [(5, 6), (5, 13)]
  | 0, 3 => [(5, 7), (5, 9)]
  | 0, 4 => [(5, 7), (5, 13)]
  | 0, 5 => [(5, 13), (5, 14)]
  | 1, 1 => [(5, 7), (5, 9)]
  | 1, 2 => [(5, 7), (5, 11)]
  | 1, 3 => [(5, 11), (5, 12)]
  | 2, 1 => [(5, 7), (5, 8), (6, 7), (6, 9)]
  | 2, 2 => [(5, 7), (5, 8), (6, 9), (6, 10)]
  | 2, 3 => [(5, 7), (5, 9)]
  | 2, 4 => [(5, 9), (5, 10)]
  | _, _ => []

/-- Initial edges for `h = 1`. -/
def m17EdgesH1 (D t sub : ℕ) : List (ℕ × ℕ) :=
  ddEdgesH1 D t ++ m17ExtraEdgesH1 t sub

/-- Label of the second high vertex `u₁` in `B₂(0)`-anchored `h = 2`:
* `mode = 0`: `u₁ ∉ B₂(0)` placed at `1 + 3D₀ - 2t₀`;
* `mode = 1`: `u₁ ∈ N₂(0)` adjacent to matched vertex `1`, placed at `D₀ + 1`;
* `mode = 2`: `u₁ ∈ N₂(0)` adjacent to unmatched vertex `2t₀ + 1`, placed at `D₀ + 2t₀ + 1`. -/
def m17High2 (D0 t0 mode : ℕ) : ℕ :=
  match mode with
  | 0 => 1 + 3 * D0 - 2 * t0
  | 1 => D0 + 1
  | 2 => D0 + 2 * t0 + 1
  | _ => 0

/-- Initial edges for `h = 3` (`sub = 0`: standard `ddEdgesH3`; `sub ∈ {1..4}`: `N(0)` matching
refinement for `n = 17, eM = 0, (4, 4, 4)`). -/
def m17EdgesH3 (eM D0 D1 D2 sub : ℕ) : List (ℕ × ℕ) :=
  ddEdgesH3 eM D0 D1 D2 ++
  match sub with
  | 2 => [(3, 4), (3, 7)]
  | 3 => [(3, 4), (3, 15)]
  | 4 => [(3, 4), (5, 6)]
  | _ => []

/-- Initial non-edges for `h = 3` (`sub = 0`: none; `sub ∈ {1..4}`: non-matching pairs in
`N(0) = {3, 4, 5, 6}` plus `H` independence). -/
def m17NonEdgesH3 (sub : ℕ) : List (ℕ × ℕ) :=
  match sub with
  | 1 => [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
  | 2 => [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
  | 3 => [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
  | 4 => [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6)]
  | _ => []

/-- Degree exceptions for `h = 4` (`pos5 = 4`: `(4, 4, 4, 4)` at `n = 16`; `pos5 ∈ {0, 1, 3}`:
unique degree-`5` vertex at `pos5` for `n = 17`). -/
def m17ExH4 (pos5 : ℕ) : List (ℕ × ℕ) :=
  [(0, if pos5 == 0 then 5 else 4),
   (1, if pos5 == 1 then 5 else 4),
   (2, 4),
   (3, if pos5 == 3 then 5 else 4)]

/-- Initial edges for `h = 4` (paw doubling graph `0-1, 0-2, 1-2, 0-3` via `L₂ = {4, 5, 6, 7}`,
plus distinct `L₁` neighbours `8 .. 15` and, when `pos5 < 4`, the extra neighbour `16` of `pos5`). -/
def m17EdgesH4 (pos5 : ℕ) : List (ℕ × ℕ) :=
  [(4, 0), (4, 1), (5, 0), (5, 2), (6, 1), (6, 2), (7, 0), (7, 3),
   (8, 0), (9, 1), (10, 1), (11, 2), (12, 2), (13, 3), (14, 3), (15, 3)] ++
  (if pos5 < 4 then [(16, pos5)] else [])

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17
