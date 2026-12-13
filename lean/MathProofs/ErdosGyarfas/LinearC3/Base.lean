import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Base graphs `K₃,₃` and `Q₃` with fixed spanning trees and chord indexing

Defines the complete bipartite graph `K₃,₃` on `Fin 6`, the 3-cube `Q₃` on `Fin 8`,
and the exact lexicographic spanning tree and chord numbering used across all
collision certificates (`4` chords for `K₃,₃`, `5` chords for `Q₃`).
-/

namespace EGLinearC3

/-- Complete bipartite graph `K₃,₃` on `Fin 6` with bipartition `{0,1,2} ⊔ {3,4,5}`. -/
def K33 : SimpleGraph (Fin 6) where
  Adj u v := u.val / 3 ≠ v.val / 3
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Three-dimensional hypercube `Q₃` on `Fin 8`, adjacent when XOR is `1`, `2`, or `4`. -/
def Q3 : SimpleGraph (Fin 8) where
  Adj u v := u.val ^^^ v.val = 1 ∨ u.val ^^^ v.val = 2 ∨ u.val ^^^ v.val = 4
  symm := ⟨fun _ _ h => by simpa only [Nat.xor_comm] using h⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- Selector for the two base graphs. -/
inductive BaseKind where
  | k33
  | q3
  deriving DecidableEq, Repr

namespace BaseKind

/-- Number of vertices of the base graph (`6` for `K₃,₃`, `8` for `Q₃`). -/
def numVerts : BaseKind → ℕ
  | .k33 => 6
  | .q3 => 8

/-- Cyclomatic number / number of non-tree chords (`4` for `K₃,₃`, `5` for `Q₃`). -/
def numChords : BaseKind → ℕ
  | .k33 => 4
  | .q3 => 5

/-- The underlying `SimpleGraph`. -/
def graph : (B : BaseKind) → SimpleGraph (Fin B.numVerts)
  | .k33 => K33
  | .q3 => Q3

/-- Computable adjacency test on `ℕ` indices. -/
def adjBool : BaseKind → ℕ → ℕ → Bool
  | .k33, u, v =>
      Nat.blt u 6 && Nat.blt v 6 && !(Nat.beq (Nat.div u 3) (Nat.div v 3))
  | .q3, u, v =>
      let x := Nat.xor u v
      Nat.blt u 8 && Nat.blt v 8 && (Nat.beq x 1 || Nat.beq x 2 || Nat.beq x 4)

/-- Oriented chord index for an undirected pair `(u, v)` with `u < v`.
Returns `some i` (`i < B.numChords`) for non-tree edges, `none` for tree edges or non-edges.
Matches the union-find lexicographic spanning tree of `both-cert.cpp` and `verify_modules.py`:
- `K₃,₃` tree edges: `(0,3), (0,4), (0,5), (1,3), (2,3)`;
  chords: `0:(1,4), 1:(1,5), 2:(2,4), 3:(2,5)`.
- `Q₃` tree edges: `(0,1), (0,2), (0,4), (1,3), (1,5), (2,6), (3,7)`;
  chords: `0:(2,3), 1:(4,5), 2:(4,6), 3:(5,7), 4:(6,7)`. -/
def chordIdxOrdered : BaseKind → ℕ → ℕ → Option ℕ
  | .k33, u, v =>
      if u == 1 && v == 4 then some 0
      else if u == 1 && v == 5 then some 1
      else if u == 2 && v == 4 then some 2
      else if u == 2 && v == 5 then some 3
      else none
  | .q3, u, v =>
      if u == 2 && v == 3 then some 0
      else if u == 4 && v == 5 then some 1
      else if u == 4 && v == 6 then some 2
      else if u == 5 && v == 7 then some 3
      else if u == 6 && v == 7 then some 4
      else none

/-- Unordered chord lookup: returns `some (idx, isForward)` where `isForward = (u < v)`. -/
def chordLookup (B : BaseKind) (u v : ℕ) : Option (ℕ × Bool) :=
  if u < v then
    (B.chordIdxOrdered u v).map (fun i => (i, true))
  else
    (B.chordIdxOrdered v u).map (fun i => (i, false))

theorem adjBool_eq_true_iff (B : BaseKind) (u v : Fin B.numVerts) :
    B.adjBool u.val v.val = true ↔ B.graph.Adj u v := by
  cases B
  · have hu : u.val < 6 := u.isLt
    have hv : v.val < 6 := v.isLt
    simp only [adjBool, graph, K33, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq, hu, hv, and_self, true_and]
    change (u.val / 3 == v.val / 3) = false ↔ u.val / 3 ≠ v.val / 3
    simp
  · have hu : u.val < 8 := u.isLt
    have hv : v.val < 8 := v.isLt
    simp only [adjBool, graph, Q3, Bool.and_eq_true, Bool.or_eq_true,
      Nat.blt_eq, Nat.beq_eq, hu, hv, and_self, true_and, or_assoc]
    rfl

theorem adjBool_lt_left {B : BaseKind} {u v : ℕ} (h : B.adjBool u v = true) :
    u < B.numVerts := by
  cases B <;> simp only [adjBool, Bool.and_eq_true, Nat.blt_eq] at h <;> exact h.1.1

theorem adjBool_lt_right {B : BaseKind} {u v : ℕ} (h : B.adjBool u v = true) :
    v < B.numVerts := by
  cases B <;> simp only [adjBool, Bool.and_eq_true, Nat.blt_eq] at h <;> exact h.1.2

theorem chordIdxOrdered_lt {B : BaseKind} {u v i : ℕ}
    (h : B.chordIdxOrdered u v = some i) : i < B.numChords := by
  cases B <;> simp only [chordIdxOrdered, numChords] at h ⊢
  · split_ifs at h <;> cases h <;> omega
  · split_ifs at h <;> cases h <;> omega

/-- Typed chord index (`Option (Fin B.numChords)`) for an ordered pair `(u, v)`. -/
def chordIdxFin (B : BaseKind) (u v : ℕ) : Option (Fin B.numChords) :=
  match h : B.chordIdxOrdered u v with
  | some i => some ⟨i, chordIdxOrdered_lt h⟩
  | none => none

theorem chordIdxOrdered_ordered {B : BaseKind} {u v i : ℕ}
    (h : B.chordIdxOrdered u v = some i) : u < v := by
  cases B <;> simp only [chordIdxOrdered] at h
  · split_ifs at h with h1 h2 h3 h4 <;> cases h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h3; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h4; omega
  · split_ifs at h with h1 h2 h3 h4 h5 <;> cases h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h3; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h4; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at h5; omega

/-- Extract base-3 digit `i` of a quotient code `q`. -/
def qDigit (q i : ℕ) : ℕ := (q / 3 ^ i) % 3

/-- Canonical quotient code: either `q = 0` or the first nonzero base-3 digit of `q` is `1`. -/
def firstNonzeroDigit (r q : ℕ) : Option ℕ :=
  (List.range r).find? (fun i => qDigit q i != 0)

def IsCanonicalQ (r q : ℕ) : Prop :=
  q < 3 ^ r ∧ ∀ i, firstNonzeroDigit r q = some i → qDigit q i = 1

end BaseKind

end EGLinearC3
