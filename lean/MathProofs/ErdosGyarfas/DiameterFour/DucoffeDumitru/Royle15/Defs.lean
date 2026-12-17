import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Cert

/-!
# Canonical root configurations for Royle's `n ≤ 15` minimal-counterexample cases (PR #140)

Computable edge and non-edge list generators for the four high-vertex-count regimes `h ∈ {0, 1, 2, 3}`
used by the kernel-checked refutation certificates in `Royle15/Certs*.lean` and matched to minimal
counterexamples in `Royle15.lean`:

* `ddEdgesH0 t`: cubic root (`h = 0`, `t ∈ {0, 1}` edges inside `N(0)`);
* `ddEdgesH1 D t`: single high vertex (`h = 1`, `deg(0) = D`, `t` matching edges in `N(0)`);
* `ddEdgesH2`, `ddNonEdgesH2`: two high vertices (`h = 2`, degrees `D₀ ≥ D₁ ≥ 4`, `c ∈ {0, 1}`
  common neighbours, matchings inside `N(0)` and `N(1)`);
* `ddEdgesH3 eM D₀ D₁ D₂`: three high vertices (`h = 3`, `eM ∈ {0, 1, 2, 3}` edges in the doubling
  graph `M` on `H`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15

open MathProofs.ErdosGyarfas.DiameterFour.Completion
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

/-- Ordered pairs `(a, b)` with `a` appearing strictly before `b` in `xs`. -/
def orderedPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ orderedPairs rest

/-- Initial edges for `h = 0` (`t = 0`: independent `N(0)`; `t = 1`: one edge in `N(0)`). -/
def ddEdgesH0 (t : ℕ) : List (ℕ × ℕ) :=
  match t with
  | 0 => [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9)]
  | 1 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 6), (3, 7)]
  | _ => []

/-- Initial edges for `h = 1`: high vertex `0` of degree `D`, `t` matching edges in `N(0) = {1..D}`,
and distinct outside neighbours in `{D+1 .. 3D - 2t}`. -/
def ddEdgesH1 (D t : ℕ) : List (ℕ × ℕ) :=
  (List.range D).map (fun i => (0, i + 1)) ++
  (List.range t).map (fun i => (2 * i + 1, 2 * i + 2)) ++
  (List.range (2 * t)).map (fun i => (i + 1, D + 1 + i)) ++
  (List.range (D - 2 * t)).flatMap (fun j =>
    [(2 * t + 1 + j, D + 1 + 2 * t + 2 * j),
     (2 * t + 1 + j, D + 1 + 2 * t + 2 * j + 1)])

/-- Matching edges inside `N(0)` for `h = 2`. -/
def ddMatch0H2 (c m2 t0 : ℕ) : List (ℕ × ℕ) :=
  let base0 := 2 + (if c == 1 then (if m2 == 1 then 2 else 1) else 0)
  (if m2 == 1 then [(2, 3)] else []) ++
  (List.range t0).map (fun k => (base0 + 2 * k, base0 + 2 * k + 1))

/-- Matching edges inside `N(1)` for `h = 2`. -/
def ddMatch1H2 (D0 m21 t1 : ℕ) : List (ℕ × ℕ) :=
  let base1 := 2 + D0
  let b1start := base1 + m21
  (if m21 == 1 then [(2, base1)] else []) ++
  (List.range t1).map (fun k => (b1start + 2 * k, b1start + 2 * k + 1))

/-- Initial edges for `h = 2`: high vertices `0, 1` of degrees `D₀, D₁`, `c ∈ {0, 1}` common
neighbour (at `2`), and matchings inside `N(0)` and `N(1)`. -/
def ddEdgesH2 (D0 D1 c m2 t0 m21 t1 : ℕ) : List (ℕ × ℕ) :=
  let rem1 := D1 - c
  let base1 := 2 + D0
  (List.range D0).map (fun i => (0, 2 + i)) ++
  (if c == 1 then [(1, 2)] else []) ++
  (List.range rem1).map (fun i => (1, base1 + i)) ++
  ddMatch0H2 c m2 t0 ++
  ddMatch1H2 D0 m21 t1

/-- Initial non-edges for `h = 2`: all non-matching pairs inside `N(0)` and inside `N(1)`. -/
def ddNonEdgesH2 (D0 D1 c m2 t0 m21 t1 : ℕ) : List (ℕ × ℕ) :=
  let rem1 := D1 - c
  let base1 := 2 + D0
  let n0 := (List.range D0).map (fun i => 2 + i)
  let n1 := (if c == 1 then [2] else []) ++ (List.range rem1).map (fun i => base1 + i)
  let m0 := ddMatch0H2 c m2 t0
  let m1 := ddMatch1H2 D0 m21 t1
  (orderedPairs n0).filter (fun p => !m0.contains p) ++
  (orderedPairs n1).filter (fun p => !m1.contains p)

/-- Canonical edges of the doubling graph `M` on `H = {0, 1, 2}` for `eM ∈ {0, 1, 2, 3}` edges. -/
def ddMEdgesH3 (eM : ℕ) : List (ℕ × ℕ) :=
  match eM with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (0, 2)]
  | 3 => [(0, 1), (0, 2), (1, 2)]
  | _ => []

/-- Initial edges for `h = 3`: high vertices `0, 1, 2` of degrees `D₀, D₁, D₂` and `eM` shared
`L₂`-neighbours matching `ddMEdgesH3 eM`, plus distinct `L₁`-neighbours. -/
def ddEdgesH3 (eM D0 D1 D2 : ℕ) : List (ℕ × ℕ) :=
  let mE := ddMEdgesH3 eM
  let dM0 := (if 1 ≤ eM then 1 else 0) + (if 2 ≤ eM then 1 else 0)
  let dM1 := (if 1 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
  let dM2 := (if 2 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
  let c0 := 3 + eM
  let c1 := c0 + (D0 - dM0)
  let c2 := c1 + (D1 - dM1)
  (mE.zipIdx).flatMap (fun ⟨(a, b), k⟩ => [(a, 3 + k), (b, 3 + k)]) ++
  (List.range (D0 - dM0)).map (fun i => (0, c0 + i)) ++
  (List.range (D1 - dM1)).map (fun i => (1, c1 + i)) ++
  (List.range (D2 - dM2)).map (fun i => (2, c2 + i))

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15
