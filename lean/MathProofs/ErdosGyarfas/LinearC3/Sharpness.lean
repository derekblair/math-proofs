import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import MathProofs.ErdosGyarfas.LinearC3.WalkKernel

/-!
# Connected sharpness witnesses at cycle length `32` (`Sharpness`)

Constructs explicit connected regular voltage lifts of `K_{3,3}` and `Q_3` by
`𝔽_p ⋊_ω C_3` (where `ω² + ω + 1 = 0` in `𝔽_p`):
- `sharpK33`: `K_{3,3}` lifted by `𝔽_{139} ⋊_{42} C_3` (`q = 1`, `a = [0, 64, 104, 73]`,
  `2,502` vertices);
- `sharpQ3`: `Q_3` lifted by `𝔽_{103} ⋊_{46} C_3` (`q = 36`, `a = [15, 75, 0, 98, 41]`,
  `2,472` vertices).

For both graphs, proves unconditionally in the Lean kernel:
1. `SimpleGraph.Connected` (spanning-tree reachability + chord generators);
2. No simple cycle of length `4`, `8`, or `16` (via meet-in-the-middle half-path
   enumeration from minimum base-vertex index);
3. Existence of a simple cycle of length `32` (explicit 32-cycle witness).
-/

namespace EGLinearC3

/-! ## Concrete `𝔽_p ⋊_ω C_3` lift definition -/

/-- Scalar `C₃`-action `x ↦ (ω : ZMod p) * x` on `ZMod p` when `ω³ ≡ 1 (mod p)`. -/
def zmodScalarAction (p ω : ℕ) (hcube : (ω * ω * ω) % p = 1) : C3Action (ZMod p) where
  toFun := {
    toFun := fun x => (ω : ZMod p) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y
  }
  cube x := by
    change (ω : ZMod p) * ((ω : ZMod p) * ((ω : ZMod p) * x)) = x
    have hmul : (ω : ZMod p) * (ω : ZMod p) * (ω : ZMod p) = ((ω * ω * ω : ℕ) : ZMod p) := by
      push_cast; ring
    rw [← mul_assoc, ← mul_assoc, hmul, ← ZMod.natCast_mod, hcube]
    simp

/-- Helper: `(zmodScalarAction p ω hcube).pow (e : ZMod 3) x = (ω^e % p : ZMod p) * x`. -/
def sharpPow (p ω e : ℕ) : ℕ :=
  if e == 0 then 1
  else if e == 1 then ω % p
  else (ω * ω) % p

theorem zmodScalarAction_pow (p ω : ℕ) (hcube : (ω * ω * ω) % p = 1)
    (e : ℕ) (he : e < 3) (x : ZMod p) :
    (zmodScalarAction p ω hcube).pow (e : ZMod 3) x = (sharpPow p ω e : ZMod p) * x := by
  interval_cases e
  · simp [sharpPow, C3Action.pow_zero]
  · simp [sharpPow, C3Action.pow_one, zmodScalarAction, ZMod.natCast_mod]
  · simp only [sharpPow, beq_iff_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false,
      Nat.cast_ofNat, C3Action.pow_two, zmodScalarAction, ZMod.natCast_mod]
    change (ω : ZMod p) * ((ω : ZMod p) * x) = ((ω * ω : ℕ) : ZMod p) * x
    push_cast; ring

/-- Chord voltage map `Fin B.numChords → SemidirectC3 (zmodScalarAction p ω hcube)`. -/
def sharpChords (B : BaseKind) (p ω q : ℕ) (hcube : (ω * ω * ω) % p = 1) (a : List ℕ) :
    Fin B.numChords → SemidirectC3 (zmodScalarAction p ω hcube) :=
  fun i => ⟨(a.getD i.val 0 : ZMod p), decodeQ B.numChords q i⟩

/-- Regular voltage lift for concrete parameters `(B, p, ω, q, a)`. -/
def sharpGraph (B : BaseKind) (p ω q : ℕ) (hcube : (ω * ω * ω) % p = 1) (a : List ℕ) :
    SimpleGraph (Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube)) :=
  voltageLift B.graph
    (gaugedVoltage B (sharpChords B p ω q hcube a))
    (gaugedVoltage_symm B _)

/-! ## Concrete parameters for `K_{3,3}` (`p = 139`) and `Q_3` (`p = 103`) -/

theorem k33_sharp_cube : (42 * 42 * 42) % 139 = 1 := by decide
theorem q3_sharp_cube : (46 * 46 * 46) % 103 = 1 := by decide

def sharpK33A : List ℕ := [0, 64, 104, 73]
def sharpQ3A : List ℕ := [15, 75, 0, 98, 41]

def sharpK33Graph :
    SimpleGraph (Fin 6 × SemidirectC3 (zmodScalarAction 139 42 k33_sharp_cube)) :=
  sharpGraph .k33 139 42 1 k33_sharp_cube sharpK33A

def sharpQ3Graph :
    SimpleGraph (Fin 8 × SemidirectC3 (zmodScalarAction 103 46 q3_sharp_cube)) :=
  sharpGraph .q3 103 46 36 q3_sharp_cube sharpQ3A

/-! ## Connectedness of `sharpK33Graph` and `sharpQ3Graph` -/

private theorem tree_edge_adj (B : BaseKind) {H : Type*} [Group H]
    (c : Fin B.numChords → H) (u v : Fin B.numVerts)
    (hadj : B.graph.Adj u v)
    (htree : if u.val < v.val then B.chordIdxOrdered u.val v.val = none
             else B.chordIdxOrdered v.val u.val = none) (g : H) :
    (voltageLift B.graph (gaugedVoltage B c) (gaugedVoltage_symm B c)).Adj (u, g) (v, g) := by
  refine ⟨hadj, ?_⟩
  unfold gaugedVoltage
  split_ifs with hlt
  · simp only [hlt, ite_true] at htree
    rw [chordIdxFin_eq_none htree, mul_one]
  · simp only [hlt, ite_false] at htree
    rw [chordIdxFin_eq_none htree, mul_one]

private theorem chord_edge_adj (B : BaseKind) {H : Type*} [Group H]
    (c : Fin B.numChords → H) (u v : Fin B.numVerts)
    (hadj : B.graph.Adj u v) (hlt : u.val < v.val) (idx : ℕ)
    (hch : B.chordIdxOrdered u.val v.val = some idx) (g : H) :
    (voltageLift B.graph (gaugedVoltage B c) (gaugedVoltage_symm B c)).Adj
      (u, g) (v, g * c ⟨idx, BaseKind.chordIdxOrdered_lt hch⟩) := by
  refine ⟨hadj, ?_⟩
  unfold gaugedVoltage
  simp only [hlt, ite_true]
  rw [chordIdxFin_eq_some hch]

private theorem k33_tree_reach {H : Type*} [Group H] (c : Fin 4 → H) (g : H) (u : Fin 6) :
    (voltageLift BaseKind.k33.graph (gaugedVoltage .k33 c) (gaugedVoltage_symm .k33 c)).Reachable
      (⟨0, by decide⟩, g) (u, g) := by
  have e03 := tree_edge_adj .k33 c ⟨0, by decide⟩ ⟨3, by decide⟩
    ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e04 := tree_edge_adj .k33 c ⟨0, by decide⟩ ⟨4, by decide⟩
    ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e05 := tree_edge_adj .k33 c ⟨0, by decide⟩ ⟨5, by decide⟩
    ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e31 := tree_edge_adj .k33 c ⟨3, by decide⟩ ⟨1, by decide⟩
    ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e32 := tree_edge_adj .k33 c ⟨3, by decide⟩ ⟨2, by decide⟩
    ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  fin_cases u
  · exact SimpleGraph.Reachable.refl _
  · exact e03.reachable.trans e31.reachable
  · exact e03.reachable.trans e32.reachable
  · exact e03.reachable
  · exact e04.reachable
  · exact e05.reachable

private theorem q3_tree_reach {H : Type*} [Group H] (c : Fin 5 → H) (g : H) (u : Fin 8) :
    (voltageLift BaseKind.q3.graph (gaugedVoltage .q3 c) (gaugedVoltage_symm .q3 c)).Reachable
      (⟨0, by decide⟩, g) (u, g) := by
  have e01 := tree_edge_adj .q3 c ⟨0, by decide⟩ ⟨1, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e02 := tree_edge_adj .q3 c ⟨0, by decide⟩ ⟨2, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e04 := tree_edge_adj .q3 c ⟨0, by decide⟩ ⟨4, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e13 := tree_edge_adj .q3 c ⟨1, by decide⟩ ⟨3, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e15 := tree_edge_adj .q3 c ⟨1, by decide⟩ ⟨5, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e26 := tree_edge_adj .q3 c ⟨2, by decide⟩ ⟨6, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  have e37 := tree_edge_adj .q3 c ⟨3, by decide⟩ ⟨7, by decide⟩
    ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) g
  fin_cases u
  · exact SimpleGraph.Reachable.refl _
  · exact e01.reachable
  · exact e02.reachable
  · exact e01.reachable.trans e13.reachable
  · exact e04.reachable
  · exact e01.reachable.trans e15.reachable
  · exact e02.reachable.trans e26.reachable
  · exact (e01.reachable.trans e13.reachable).trans e37.reachable

private theorem reach_mul_pow {V H : Type*} [Group H] {G : SimpleGraph (V × H)}
    (u : V) (a : H) (hstep : ∀ g : H, G.Reachable (u, g) (u, g * a))
    (g : H) (k : ℕ) :
    G.Reachable (u, g) (u, g * a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hstep (g * a ^ k)
    rw [mul_assoc, ← pow_succ] at h1
    exact ih.trans h1

private theorem semidirect_pure_trans_pow {p ω : ℕ} (hcube : (ω * ω * ω) % p = 1)
    (a : ZMod p) (k : ℕ) :
    (⟨a, 0⟩ : SemidirectC3 (zmodScalarAction p ω hcube)) ^ k = ⟨(k : ZMod p) * a, 0⟩ := by
  induction k with
  | zero =>
    apply SemidirectC3.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply SemidirectC3.ext
    · simp only [SemidirectC3.mul_trans, C3Action.pow_zero]
      push_cast; ring
    · simp [SemidirectC3.mul_exp]

private theorem semidirect_pure_exp_pow {p ω : ℕ} (hcube : (ω * ω * ω) % p = 1) (k : ℕ) :
    (⟨0, 1⟩ : SemidirectC3 (zmodScalarAction p ω hcube)) ^ k = ⟨0, (k : ZMod 3)⟩ := by
  induction k with
  | zero => apply SemidirectC3.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply SemidirectC3.ext
    · simp [SemidirectC3.mul_trans]
    · simp [SemidirectC3.mul_exp]

theorem sharpK33_connected : sharpK33Graph.Connected := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ v : Fin 6 × SemidirectC3 (zmodScalarAction 139 42 k33_sharp_cube),
      sharpK33Graph.Reachable (⟨0, by omega⟩, 1) v := by
    rintro ⟨u, ⟨t, e⟩⟩
    let c := sharpChords .k33 139 42 1 k33_sharp_cube sharpK33A
    -- Chord 1 = (1, 5) has voltage `⟨64, 0⟩`; chord 0 = (1, 4) has voltage `⟨0, 1⟩`.
    let g1 : SemidirectC3 (zmodScalarAction 139 42 k33_sharp_cube) := ⟨64, 0⟩
    let g0 : SemidirectC3 (zmodScalarAction 139 42 k33_sharp_cube) := ⟨0, 1⟩
    have hch1 : ∀ g, sharpK33Graph.Reachable (⟨0, by decide⟩, g) (⟨0, by decide⟩, g * g1) := by
      intro g
      have h1 := k33_tree_reach c g ⟨1, by decide⟩
      have h2 := (chord_edge_adj .k33 c ⟨1, by decide⟩ ⟨5, by decide⟩
        ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) 1
        (by decide : BaseKind.k33.chordIdxOrdered 1 5 = some 1) g).reachable
      have h3 := (k33_tree_reach c (g * c ⟨1, by decide⟩) ⟨5, by decide⟩).symm
      have hc1 : c ⟨1, by decide⟩ = g1 := by
        apply SemidirectC3.ext <;> decide
      rw [← hc1]
      exact (h1.trans h2).trans h3
    have hch0 : ∀ g, sharpK33Graph.Reachable (⟨0, by decide⟩, g) (⟨0, by decide⟩, g * g0) := by
      intro g
      have h1 := k33_tree_reach c g ⟨1, by decide⟩
      have h2 := (chord_edge_adj .k33 c ⟨1, by decide⟩ ⟨4, by decide⟩
        ((BaseKind.k33.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) 0
        (by decide : BaseKind.k33.chordIdxOrdered 1 4 = some 0) g).reachable
      have h3 := (k33_tree_reach c (g * c ⟨0, by decide⟩) ⟨4, by decide⟩).symm
      have hc0 : c ⟨0, by decide⟩ = g0 := by
        apply SemidirectC3.ext <;> decide
      rw [← hc0]
      exact (h1.trans h2).trans h3
    -- Reach `(0, ⟨t, 0⟩)` via `(63 * t.val)` steps of chord 1 (since `63 * 64 ≡ 1 mod 139`).
    have hreach_t : sharpK33Graph.Reachable (⟨0, by decide⟩, 1) (⟨0, by decide⟩, ⟨t, 0⟩) := by
      have hr := reach_mul_pow (⟨0, by decide⟩ : Fin 6) g1 hch1 1 (63 * t.val)
      rw [one_mul, semidirect_pure_trans_pow] at hr
      have hmul : ((63 * t.val : ℕ) : ZMod 139) * (64 : ZMod 139) = t := by
        have h63 : (63 : ZMod 139) * (64 : ZMod 139) = 1 := by decide
        push_cast
        calc (63 : ZMod 139) * (t.val : ZMod 139) * 64
            = (63 * 64 : ZMod 139) * (t.val : ZMod 139) := by ring
          _ = 1 * (t.val : ZMod 139) := by rw [h63]
          _ = t := by simp
      rw [hmul] at hr
      exact hr
    -- Reach `(0, ⟨t, e⟩)` via `e.val` steps of chord 0.
    have hreach_te : sharpK33Graph.Reachable (⟨0, by decide⟩, ⟨t, 0⟩) (⟨0, by decide⟩, ⟨t, e⟩) := by
      have hr := reach_mul_pow (⟨0, by decide⟩ : Fin 6) g0 hch0 ⟨t, 0⟩ e.val
      rw [semidirect_pure_exp_pow] at hr
      have hprod : (⟨t, 0⟩ : SemidirectC3 (zmodScalarAction 139 42 k33_sharp_cube)) *
          ⟨0, (e.val : ZMod 3)⟩ = ⟨t, e⟩ := by
        apply SemidirectC3.ext
        · simp [SemidirectC3.mul_trans]
        · simp [SemidirectC3.mul_exp]
      rw [hprod] at hr
      exact hr
    exact (hreach_t.trans hreach_te).trans (k33_tree_reach c ⟨t, e⟩ u)
  exact (h0 x).symm.trans (h0 y)

theorem sharpQ3_connected : sharpQ3Graph.Connected := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ v : Fin 8 × SemidirectC3 (zmodScalarAction 103 46 q3_sharp_cube),
      sharpQ3Graph.Reachable (⟨0, by omega⟩, 1) v := by
    rintro ⟨u, ⟨t, e⟩⟩
    let c := sharpChords .q3 103 46 36 q3_sharp_cube sharpQ3A
    -- Chord 0 = (2, 3) has voltage `⟨15, 0⟩`; chord 2 = (4, 6) has voltage `⟨0, 1⟩`.
    let g0 : SemidirectC3 (zmodScalarAction 103 46 q3_sharp_cube) := ⟨15, 0⟩
    let g2 : SemidirectC3 (zmodScalarAction 103 46 q3_sharp_cube) := ⟨0, 1⟩
    have hch0 : ∀ g, sharpQ3Graph.Reachable (⟨0, by decide⟩, g) (⟨0, by decide⟩, g * g0) := by
      intro g
      have h1 := q3_tree_reach c g ⟨2, by decide⟩
      have h2 := (chord_edge_adj .q3 c ⟨2, by decide⟩ ⟨3, by decide⟩
        ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) 0
        (by decide : BaseKind.q3.chordIdxOrdered 2 3 = some 0) g).reachable
      have h3 := (q3_tree_reach c (g * c ⟨0, by decide⟩) ⟨3, by decide⟩).symm
      have hc0 : c ⟨0, by decide⟩ = g0 := by
        apply SemidirectC3.ext <;> decide
      rw [← hc0]
      exact (h1.trans h2).trans h3
    have hch2 : ∀ g, sharpQ3Graph.Reachable (⟨0, by decide⟩, g) (⟨0, by decide⟩, g * g2) := by
      intro g
      have h1 := q3_tree_reach c g ⟨4, by decide⟩
      have h2 := (chord_edge_adj .q3 c ⟨4, by decide⟩ ⟨6, by decide⟩
        ((BaseKind.q3.adjBool_eq_true_iff _ _).1 (by decide)) (by decide) 2
        (by decide : BaseKind.q3.chordIdxOrdered 4 6 = some 2) g).reachable
      have h3 := (q3_tree_reach c (g * c ⟨2, by decide⟩) ⟨6, by decide⟩).symm
      have hc2 : c ⟨2, by decide⟩ = g2 := by
        apply SemidirectC3.ext <;> decide
      rw [← hc2]
      exact (h1.trans h2).trans h3
    -- Reach `(0, ⟨t, 0⟩)` via `(55 * t.val)` steps of chord 0 (since `55 * 15 ≡ 1 mod 103`).
    have hreach_t : sharpQ3Graph.Reachable (⟨0, by decide⟩, 1) (⟨0, by decide⟩, ⟨t, 0⟩) := by
      have hr := reach_mul_pow (⟨0, by decide⟩ : Fin 8) g0 hch0 1 (55 * t.val)
      rw [one_mul, semidirect_pure_trans_pow] at hr
      have hmul : ((55 * t.val : ℕ) : ZMod 103) * (15 : ZMod 103) = t := by
        have h55 : (55 : ZMod 103) * (15 : ZMod 103) = 1 := by decide
        push_cast
        calc (55 : ZMod 103) * (t.val : ZMod 103) * 15
            = (55 * 15 : ZMod 103) * (t.val : ZMod 103) := by ring
          _ = 1 * (t.val : ZMod 103) := by rw [h55]
          _ = t := by simp
      rw [hmul] at hr
      exact hr
    have hreach_te : sharpQ3Graph.Reachable (⟨0, by decide⟩, ⟨t, 0⟩) (⟨0, by decide⟩, ⟨t, e⟩) := by
      have hr := reach_mul_pow (⟨0, by decide⟩ : Fin 8) g2 hch2 ⟨t, 0⟩ e.val
      rw [semidirect_pure_exp_pow] at hr
      have hprod : (⟨t, 0⟩ : SemidirectC3 (zmodScalarAction 103 46 q3_sharp_cube)) *
          ⟨0, (e.val : ZMod 3)⟩ = ⟨t, e⟩ := by
        apply SemidirectC3.ext
        · simp [SemidirectC3.mul_trans]
        · simp [SemidirectC3.mul_exp]
      rw [hprod] at hr
      exact hr
    exact (hreach_t.trans hreach_te).trans (q3_tree_reach c ⟨t, e⟩ u)
  exact (h0 x).symm.trans (h0 y)

/-! ## Meet-in-the-middle exclusion of `4`-, `8`-, and `16`-cycles -/

/-- One lifted step `(u, t, e) → (v, t', e')` in `ℕ × ℕ × ℕ` coordinates (`t < p, e < 3`). -/
def sharpStep (B : BaseKind) (p ω q : ℕ) (a : List ℕ) (u t e v : ℕ) : ℕ × ℕ × ℕ :=
  if u < v then
    match B.chordIdxOrdered u v with
    | none => (v, t, e)
    | some idx =>
        let ai := a.getD idx 0
        let bi := BaseKind.qDigit q idx
        (v, (t + sharpPow p ω e * ai) % p, (e + bi) % 3)
  else
    match B.chordIdxOrdered v u with
    | none => (v, t, e)
    | some idx =>
        let ai := a.getD idx 0
        let bi := BaseKind.qDigit q idx
        let e' := (e + 3 - bi) % 3
        (v, (t + (p - 1) * (sharpPow p ω e' * ai)) % p, e')

/-- All valid neighbors of `(u, t, e)` with base vertex `v ≥ minV`. -/
def sharpNeighbors (B : BaseKind) (p ω q : ℕ) (a : List ℕ) (minV u t e : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range B.numVerts).filter (fun v => Nat.ble minV v && B.adjBool u v)).map
    (sharpStep B p ω q a u t e)

/-- Enumerate all simple `d`-step paths starting at `(minV, 0, 0)` with all base vertices `≥ minV`,
stored in reverse order (current endpoint at head, `(minV, 0, 0)` at tail). -/
def simplePaths (B : BaseKind) (p ω q : ℕ) (a : List ℕ) (minV : ℕ) :
    ℕ → List (List (ℕ × ℕ × ℕ))
  | 0 => [[(minV, 0, 0)]]
  | d + 1 =>
      (simplePaths B p ω q a minV d).flatMap (fun path =>
        match path with
        | [] => []
        | (u, t, e) :: _ =>
            (sharpNeighbors B p ω q a minV u t e).filterMap (fun nxt =>
              if !path.contains nxt then some (nxt :: path) else none))

/-- Check that no two simple `h`-paths from `(minV, 0, 0)` share an endpoint while having
disjoint interiors (no shared vertex distinct from `(minV, 0, 0)` and the common endpoint). -/
def noShortCycleMITM (B : BaseKind) (p ω q : ℕ) (a : List ℕ) (h : ℕ) : Bool :=
  allLt B.numVerts (fun minV =>
    let ps := simplePaths B p ω q a minV h
    ps.all (fun p1 =>
      ps.all (fun p2 =>
        match p1, p2 with
        | end1 :: rest1, end2 :: rest2 =>
            if end1 == end2 then
              rest1.any (fun v => v != (minV, 0, 0) && rest2.contains v)
            else true
        | _, _ => true)))

/-- Encode a vertex of `sharpGraph` as a `Nat` triple `(u.val, t.val, e.val)`. -/
def encVert {B : BaseKind} {p ω : ℕ} {hcube : (ω * ω * ω) % p = 1}
    (v : Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube)) : ℕ × ℕ × ℕ :=
  (v.1.val, v.2.trans.val, v.2.exp.val)

private theorem encVert_injective {B : BaseKind} {p ω : ℕ} [NeZero p]
    {hcube : (ω * ω * ω) % p = 1} :
    Function.Injective (@encVert B p ω hcube) := by
  intro x y hxy
  have h1 : x.1.val = y.1.val := (Prod.mk.inj hxy).1
  have h2 : x.2.trans.val = y.2.trans.val := (Prod.mk.inj (Prod.mk.inj hxy).2).1
  have h3 : x.2.exp.val = y.2.exp.val := (Prod.mk.inj (Prod.mk.inj hxy).2).2
  apply Prod.ext
  · exact Fin.ext h1
  · apply SemidirectC3.ext
    · exact ZMod.val_injective p h2
    · exact ZMod.val_injective 3 h3

private theorem sharpStep_eq_encVert (B : BaseKind) {p ω q : ℕ} [NeZero p]
    (hcube : (ω * ω * ω) % p = 1) (a : List ℕ)
    (x y : Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube))
    (hadj : (sharpGraph B p ω q hcube a).Adj x y) :
    sharpStep B p ω q a x.1.val x.2.trans.val x.2.exp.val y.1.val = encVert y := by
  rcases hadj with ⟨hbadj, hmul⟩
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have he_lt : x.2.exp.val < 3 := ZMod.val_lt x.2.exp
  have hneg_p : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hcast : ((p - 1 : ℕ) : ZMod p) + (1 : ZMod p) = 0 := by
      calc ((p - 1 : ℕ) : ZMod p) + (1 : ZMod p)
          = ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by simp
        _ = (((p - 1) + 1 : ℕ) : ZMod p) := (Nat.cast_add (p - 1) 1).symm
        _ = (p : ZMod p) := by rw [Nat.sub_add_cancel hp0]
        _ = 0 := ZMod.natCast_self p
    exact eq_neg_of_add_eq_zero_left hcast
  unfold sharpStep encVert
  unfold gaugedVoltage at hmul
  split_ifs with hlt
  · simp only [hlt, ite_true] at hmul
    cases hch : B.chordIdxOrdered x.1.val y.1.val with
    | none =>
      rw [chordIdxFin_eq_none hch, mul_one] at hmul
      rw [hmul]
    | some idx =>
      rw [chordIdxFin_eq_some hch] at hmul
      dsimp only [sharpChords] at hmul
      rw [hmul]
      simp only [SemidirectC3.mul_trans, SemidirectC3.mul_exp]
      have hpow := zmodScalarAction_pow p ω hcube x.2.exp.val he_lt (a.getD idx 0 : ZMod p)
      rw [ZMod.natCast_zmod_val] at hpow
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [hpow]
        have hcast : (x.2.trans + (sharpPow p ω x.2.exp.val : ZMod p) * (a.getD idx 0 : ZMod p)) =
            (((x.2.trans.val + sharpPow p ω x.2.exp.val * a.getD idx 0) : ℕ) : ZMod p) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast]
      · unfold decodeQ
        dsimp only
        have hcast : x.2.exp + (BaseKind.qDigit q idx : ZMod 3) =
            (((x.2.exp.val + BaseKind.qDigit q idx) : ℕ) : ZMod 3) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast]
  · simp only [hlt, ite_false] at hmul
    cases hch : B.chordIdxOrdered y.1.val x.1.val with
    | none =>
      rw [chordIdxFin_eq_none hch, mul_one] at hmul
      rw [hmul]
    | some idx =>
      rw [chordIdxFin_eq_some hch] at hmul
      dsimp only [sharpChords] at hmul
      rw [hmul]
      simp only [SemidirectC3.mul_trans, SemidirectC3.mul_exp, SemidirectC3.inv_trans,
        SemidirectC3.inv_exp]
      have hdig_lt : BaseKind.qDigit q idx < 3 := Nat.mod_lt _ (by omega)
      set en := (x.2.exp.val + 3 - BaseKind.qDigit q idx) % 3
      have hen_lt : en < 3 := Nat.mod_lt _ (by omega)
      have hen_zmod : x.2.exp + -(decodeQ B.numChords q ⟨idx, BaseKind.chordIdxOrdered_lt hch⟩) =
          (en : ZMod 3) := by
        unfold decodeQ
        dsimp only
        have hcast : en = (x.2.exp.val + (3 - BaseKind.qDigit q idx)) % 3 := by
          dsimp only [en]; congr 1; omega
        rw [hcast, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
        have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
        rw [h3, zero_sub]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [map_neg, ← (zmodScalarAction p ω hcube).pow_add, hen_zmod,
            zmodScalarAction_pow p ω hcube en hen_lt]
        have hcast : x.2.trans + -((sharpPow p ω en : ZMod p) * (a.getD idx 0 : ZMod p)) =
            (((x.2.trans.val + (p - 1) * (sharpPow p ω en * a.getD idx 0)) : ℕ) : ZMod p) := by
          push_cast
          rw [ZMod.natCast_zmod_val, hneg_p]
          ring
        rw [hcast, ZMod.val_natCast]
      · rw [hen_zmod, ZMod.val_natCast_of_lt hen_lt]

private theorem simplePaths_complete (B : BaseKind) {p ω q : ℕ} [NeZero p]
    (hcube : (ω * ω * ω) % p = 1) (a : List ℕ) (minV : ℕ) (d : ℕ)
    (path : Fin (d + 1) → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube))
    (hstart : encVert (path 0) = (minV, 0, 0))
    (hmin : ∀ k, minV ≤ (path k).1.val)
    (hinj : Function.Injective path)
    (hadj : ∀ k : Fin d, (sharpGraph B p ω q hcube a).Adj
      (path ⟨k.val, by omega⟩) (path ⟨k.val + 1, by omega⟩)) :
    ((List.finRange (d + 1)).map (fun k => encVert (path k))).reverse ∈
      simplePaths B p ω q a minV d := by
  induction d with
  | zero =>
    simp [simplePaths, List.finRange_succ, hstart]
  | succ d ih =>
    let pref : Fin (d + 1) → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube) :=
      fun k => path ⟨k.val, by omega⟩
    have hpref_mem : ((List.finRange (d + 1)).map (fun k => encVert (pref k))).reverse ∈
        simplePaths B p ω q a minV d :=
      ih pref hstart (fun k => hmin ⟨k.val, by omega⟩)
        (fun x y hxy => Fin.ext (by have := congrArg Fin.val (hinj hxy); exact this))
        (fun k => hadj ⟨k.val, by omega⟩)
    set Lpref := ((List.finRange (d + 1)).map (fun k => encVert (pref k))).reverse
    have hLfull : ((List.finRange (d + 2)).map (fun k => encVert (path k))).reverse =
        encVert (path ⟨d + 1, by omega⟩) :: Lpref := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
      simp only [Lpref, pref, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.map_map, Function.comp_def]
      rfl
    rw [hLfull]
    unfold simplePaths
    rw [List.mem_flatMap]
    refine ⟨Lpref, hpref_mem, ?_⟩
    have hhead : ∃ tail, Lpref = encVert (path ⟨d, by omega⟩) :: tail := by
      have h1 : Lpref = encVert (pref ⟨d, by omega⟩) ::
          ((List.finRange d).map (fun k => encVert (pref ⟨k.val, by omega⟩))).reverse := by
        dsimp only [Lpref]
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.map_map, Function.comp_def]
        rfl
      exact ⟨_, h1⟩
    rcases hhead with ⟨tail, htail⟩
    rw [htail]
    dsimp only
    rw [List.mem_filterMap]
    refine ⟨encVert (path ⟨d + 1, by omega⟩), ?_, ?_⟩
    · unfold sharpNeighbors
      rw [List.mem_map]
      refine ⟨(path ⟨d + 1, by omega⟩).1.val, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨List.mem_range.2 (path ⟨d + 1, by omega⟩).1.isLt, ?_⟩
        rw [Bool.and_eq_true, Nat.ble_eq]
        refine ⟨hmin ⟨d + 1, by omega⟩, ?_⟩
        exact (B.adjBool_eq_true_iff _ _).2 (hadj ⟨d, by omega⟩).1
      · exact sharpStep_eq_encVert B hcube a _ _ (hadj ⟨d, by omega⟩)
    · have hnotmem : (encVert (path ⟨d, by omega⟩) :: tail).contains
          (encVert (path ⟨d + 1, by omega⟩)) = false := by
        rw [← htail]
        rw [Bool.eq_false_iff]
        intro hmem
        have hm := List.mem_reverse.1 (List.contains_iff_mem.1 hmem)
        rw [List.mem_map] at hm
        rcases hm with ⟨k, _, hk⟩
        have heq := hinj (encVert_injective hk)
        have hval := congrArg Fin.val heq
        dsimp only [pref] at hval
        omega
      rw [hnotmem]
      rfl

/-- Left-translation by `g⁻¹` preserves adjacency in `voltageLift`. -/
private theorem voltageLift_adj_left_mul {V H : Type*} [Group H]
    {G : SimpleGraph V} {α : V → V → H} (hα : ∀ u v, G.Adj u v → α v u = (α u v)⁻¹)
    (c : H) {x y : V × H}
    (hadj : (voltageLift G α hα).Adj x y) :
    (voltageLift G α hα).Adj (x.1, c * x.2) (y.1, c * y.2) := by
  rcases hadj with ⟨h1, h2⟩
  exact ⟨h1, by rw [h2, mul_assoc]⟩

/-- Soundness of the meet-in-the-middle checker: `noShortCycleMITM ... h = true` implies
no simple cycle of length `2 * h` (`h ≥ 2`). -/
theorem noShortCycleMITM_sound (B : BaseKind) {p ω q : ℕ} [NeZero p]
    (hcube : (ω * ω * ω) % p = 1) (a : List ℕ) {h : ℕ} (hh : 2 ≤ h)
    (hcheck : noShortCycleMITM B p ω q a h = true) :
    ¬ HasSimpleCycle (sharpGraph B p ω q hcube a).Adj (2 * h) := by
  intro ⟨_, v, hinj, hadj⟩
  have hpos : 0 < 2 * h := by omega
  have : NeZero (2 * h) := ⟨by omega⟩
  have hne : (Finset.univ : Finset (Fin (2 * h))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  -- Pick `k₀` minimizing `(v k).1.val`.
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin (2 * h) => (v k).1.val) hne
  set minV := (v k₀).1.val
  set g₀ := (v k₀).2
  have hminV_lt : minV < B.numVerts := (v k₀).1.isLt
  -- Rotate by `k₀` and left-translate by `g₀⁻¹`.
  let rot : Fin (2 * h) → Fin (2 * h) := fun m => ⟨(k₀.val + m.val) % (2 * h), Nat.mod_lt _ hpos⟩
  have hrot_inj : Function.Injective rot := by
    intro m₁ m₂ hm
    have hv : (k₀.val + m₁.val) % (2 * h) = (k₀.val + m₂.val) % (2 * h) := by
      simpa [rot] using congrArg Fin.val hm
    have hk0 := k₀.isLt; have hm1 := m₁.isLt; have hm2 := m₂.isLt
    apply Fin.ext
    by_cases h1 : k₀.val + m₁.val < 2 * h <;> by_cases h2 : k₀.val + m₂.val < 2 * h
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_next : ∀ m : Fin (2 * h), next (rot m) = rot (next m) := by
    intro m
    apply Fin.ext
    change ((k₀.val + m.val) % (2 * h) + 1) % (2 * h) = (k₀.val + (m.val + 1) % (2 * h)) % (2 * h)
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  let w : Fin (2 * h) → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube) :=
    fun m => ((v (rot m)).1, g₀⁻¹ * (v (rot m)).2)
  have hw_inj : Function.Injective w := by
    intro m₁ m₂ hm
    dsimp only [w] at hm
    have h1 : (v (rot m₁)).1 = (v (rot m₂)).1 := (Prod.mk.inj hm).1
    have h2 : (v (rot m₁)).2 = (v (rot m₂)).2 := mul_left_cancel (Prod.mk.inj hm).2
    exact hrot_inj (hinj (Prod.ext h1 h2))
  have hw_adj : ∀ m : Fin (2 * h), (sharpGraph B p ω q hcube a).Adj (w m) (w (next m)) := by
    intro m
    have h := voltageLift_adj_left_mul (gaugedVoltage_symm B _) g₀⁻¹ (hadj (rot m))
    simpa only [sharpGraph, w, hrot_next] using h
  have hw_min : ∀ m : Fin (2 * h), minV ≤ (w m).1.val := fun m => hk₀_min (rot m) (Finset.mem_univ _)
  have hw0 : encVert (w 0) = (minV, 0, 0) := by
    have h0 : rot 0 = k₀ := Fin.ext (by
      change (k₀.val + 0) % (2 * h) = k₀.val
      rw [add_zero, Nat.mod_eq_of_lt k₀.isLt])
    have hinv : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
    unfold encVert w
    rw [h0]
    change (minV, (g₀⁻¹ * g₀).trans.val, (g₀⁻¹ * g₀).exp.val) = (minV, 0, 0)
    rw [hinv]
    simp [SemidirectC3.one_trans, SemidirectC3.one_exp]
  -- Two simple `h`-paths from `w 0` to `w h`: forward `P₁` and backward `P₂`.
  let p1 : Fin (h + 1) → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube) :=
    fun k => w ⟨k.val, by have := k.isLt; omega⟩
  let p2 : Fin (h + 1) → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube) :=
    fun k => if hk : k.val = 0 then w 0 else w ⟨2 * h - k.val, by have := k.isLt; omega⟩
  have hp1_mem : ((List.finRange (h + 1)).map (fun k => encVert (p1 k))).reverse ∈
      simplePaths B p ω q a minV h := by
    refine simplePaths_complete B hcube a minV h p1 hw0 (fun k => hw_min _) ?_ ?_
    · intro x y hxy
      exact Fin.ext (by have := congrArg Fin.val (hw_inj hxy); exact this)
    · intro k
      have hklt := k.isLt
      have hadj_k := hw_adj ⟨k.val, by omega⟩
      have hsucc : next (⟨k.val, by omega⟩ : Fin (2 * h)) = ⟨k.val + 1, by omega⟩ := by
        apply Fin.ext
        change (k.val + 1) % (2 * h) = k.val + 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsucc] at hadj_k
      exact hadj_k
  have hp2_mem : ((List.finRange (h + 1)).map (fun k => encVert (p2 k))).reverse ∈
      simplePaths B p ω q a minV h := by
    refine simplePaths_complete B hcube a minV h p2 (by simp [p2, hw0])
      (fun k => by dsimp only [p2]; split_ifs <;> exact hw_min _) ?_ ?_
    · intro x y hxy
      have hxlt := x.isLt; have hylt := y.isLt
      dsimp only [p2] at hxy
      split_ifs at hxy with hx hy hy
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val (hw_inj hxy); simp only [Fin.val_zero] at hv; omega
      · have hv := congrArg Fin.val (hw_inj hxy); simp only [Fin.val_zero] at hv; omega
      · have hv := congrArg Fin.val (hw_inj hxy); dsimp only at hv; omega
    · intro k
      have hklt := k.isLt
      dsimp only [p2]
      by_cases hk0 : k.val = 0
      · simp only [hk0, dite_true, show ¬ (0 + 1 = 0) by omega, dite_false]
        have hadj_k := (sharpGraph B p ω q hcube a).symm.symm _ _ (hw_adj ⟨2 * h - 1, by omega⟩)
        have hwrap : next (⟨2 * h - 1, by omega⟩ : Fin (2 * h)) = 0 := by
          apply Fin.ext
          change ((2 * h - 1) + 1) % (2 * h) = 0
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hwrap] at hadj_k
        exact hadj_k
      · simp only [hk0, dite_false, show ¬ (k.val + 1 = 0) by omega]
        have hadj_k := (sharpGraph B p ω q hcube a).symm.symm _ _
          (hw_adj ⟨2 * h - (k.val + 1), by omega⟩)
        have hstep : next (⟨2 * h - (k.val + 1), by omega⟩ : Fin (2 * h)) =
            ⟨2 * h - k.val, by omega⟩ := by
          apply Fin.ext
          change (2 * h - (k.val + 1) + 1) % (2 * h) = 2 * h - k.val
          rw [show 2 * h - (k.val + 1) + 1 = 2 * h - k.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hstep] at hadj_k
        exact hadj_k
  -- Extract the MITM contradiction!
  unfold noShortCycleMITM at hcheck
  have hmin_ok := (allLt_eq_true_iff _ _).1 hcheck minV hminV_lt
  have hpair_ok := List.all_eq_true.1 (List.all_eq_true.1 hmin_ok _ hp1_mem) _ hp2_mem
  have hrev1 : ((List.finRange (h + 1)).map (fun k => encVert (p1 k))).reverse =
      encVert (w ⟨h, by omega⟩) :: ((List.finRange h).map (fun k => encVert (p1 ⟨k.val, by omega⟩))).reverse := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
    simp only [p1, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_map, Function.comp_def]
    rfl
  have hrev2 : ((List.finRange (h + 1)).map (fun k => encVert (p2 k))).reverse =
      encVert (w ⟨h, by omega⟩) :: ((List.finRange h).map (fun k => encVert (p2 ⟨k.val, by omega⟩))).reverse := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append]
    simp only [p2, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_map, Function.comp_def, Fin.val_last,
      show ¬ (h = 0) by omega, dite_false, show 2 * h - h = h by omega]
    rfl
  rw [hrev1, hrev2] at hpair_ok
  simp only [beq_self_eq_true, ite_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hpair_ok
  rcases hpair_ok with ⟨v0, hv0_mem1, hv0_ne0, hv0_mem2⟩
  have hm1 := List.mem_reverse.1 hv0_mem1
  have hm2 := List.mem_reverse.1 (List.contains_iff_mem.1 hv0_mem2)
  rw [List.mem_map] at hm1 hm2
  rcases hm1 with ⟨a1, _, ha1⟩
  rcases hm2 with ⟨a2, _, ha2⟩
  have ha1_ne0 : a1.val ≠ 0 := by
    intro h0
    apply hv0_ne0
    rw [← ha1]
    have : (⟨a1.val, by omega⟩ : Fin (2 * h)) = 0 := Fin.ext h0
    simpa [p1, this] using hw0
  have ha2_ne0 : a2.val ≠ 0 := by
    intro h0
    apply hv0_ne0
    rw [← ha2]
    simp [p2, h0, hw0]
  have heq : p1 ⟨a1.val, by omega⟩ = p2 ⟨a2.val, by omega⟩ :=
    encVert_injective (ha1.trans ha2.symm)
  dsimp only [p1, p2] at heq
  simp only [ha2_ne0, dite_false] at heq
  have hidx_eq := congrArg Fin.val (hw_inj heq)
  dsimp only at hidx_eq
  omega

/-! ## Explicit `32`-cycle verifier -/

/-- Check that a bit-packed 32-walk in `sharpGraph` is a simple 32-cycle. -/
def checkSharp32Cycle (B : BaseKind) (p ω q : ℕ) (a : List ℕ) (walkBits : ℕ) : Bool :=
  walkValid B 5 walkBits &&
  let rec build : ℕ → ℕ → ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Bool
    | 0, _, cur, acc =>
        cur == (walkVert walkBits 0, 0, 0) && acc.length == 32
    | fuel + 1, k, (u, t, e), acc =>
        let nxt := sharpStep B p ω q a u t e (walkVert walkBits (k + 1))
        if fuel == 0 then
          build 0 (k + 1) nxt acc
        else if acc.contains nxt then false
        else build fuel (k + 1) nxt (nxt :: acc)
  let s0 := (walkVert walkBits 0, 0, 0)
  build 32 0 s0 [s0]

theorem checkSharp32Cycle_sound (B : BaseKind) {p ω q : ℕ} [NeZero p]
    (hcube : (ω * ω * ω) % p = 1) (a : List ℕ) (walkBits : ℕ)
    (hcheck : checkSharp32Cycle B p ω q a walkBits = true) :
    HasSimpleCycle (sharpGraph B p ω q hcube a).Adj 32 := by
  unfold checkSharp32Cycle at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨hvalid, hbuild⟩
  let c := sharpChords B p ω q hcube a
  let vert : Fin 32 → Fin B.numVerts × SemidirectC3 (zmodScalarAction p ω hcube) :=
    fun k => liftedVert B c hvalid k
  -- Helper: relate `checkSharp32Cycle.build` to `liftedGroup` states.
  have hgo : ∀ (fuel k : ℕ) (hk : k + fuel = 32) (hposf : 0 < fuel) (acc : List (ℕ × ℕ × ℕ)),
      (∀ t (ht : t ≤ k), encVert (⟨walkVert walkBits t,
        BaseKind.adjBool_lt_left ((walkValid_bounds hvalid).2.2.2 t (by omega))⟩,
        liftedGroup B c hvalid t (by omega)) ∈ acc) →
      (∀ t₁ t₂ (h1 : t₁ ≤ k) (h2 : t₂ ≤ k),
        encVert (⟨walkVert walkBits t₁,
          BaseKind.adjBool_lt_left ((walkValid_bounds hvalid).2.2.2 t₁ (by omega))⟩,
          liftedGroup B c hvalid t₁ (by omega)) =
        encVert (⟨walkVert walkBits t₂,
          BaseKind.adjBool_lt_left ((walkValid_bounds hvalid).2.2.2 t₂ (by omega))⟩,
          liftedGroup B c hvalid t₂ (by omega)) → t₁ = t₂) →
      checkSharp32Cycle.build B p ω q a walkBits fuel k
        (encVert (⟨walkVert walkBits k,
          BaseKind.adjBool_lt_left ((walkValid_bounds hvalid).2.2.2 k (by omega))⟩,
          liftedGroup B c hvalid k (by omega))) acc = true →
      liftedGroup B c hvalid 32 (le_refl _) = 1 ∧
      Function.Injective vert := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hposf; omega
    | succ fuel ih =>
      intro k hk _ acc hmem hinj hb
      have hk_lt : k < 32 := by omega
      unfold checkSharp32Cycle.build at hb
      have hadj_step : (sharpGraph B p ω q hcube a).Adj
          (⟨walkVert walkBits k, BaseKind.adjBool_lt_left ((walkValid_bounds hvalid).2.2.2 k hk_lt)⟩,
           liftedGroup B c hvalid k (by omega))
          (⟨walkVert walkBits (k + 1), BaseKind.adjBool_lt_right ((walkValid_bounds hvalid).2.2.2 k hk_lt)⟩,
           liftedGroup B c hvalid (k + 1) (by omega)) := by
        refine ⟨(B.adjBool_eq_true_iff _ _).1 ((walkValid_bounds hvalid).2.2.2 k hk_lt), rfl⟩
      have hstep_eq := sharpStep_eq_encVert B hcube a _ _ hadj_step
      dsimp only [encVert] at hb hstep_eq
      rw [hstep_eq] at hb
      cases fuel with
      | zero =>
        simp only [beq_self_eq_true, ite_true] at hb
        have hk31 : k + 1 = 32 := by omega
        unfold checkSharp32Cycle.build at hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨hcur, _⟩
        refine ⟨?_, ?_⟩
        · have ht0 : (liftedGroup B c hvalid 32 (le_refl _)).trans.val =
              (1 : SemidirectC3 (zmodScalarAction p ω hcube)).trans.val := by
            have h := (Prod.mk.inj (Prod.mk.inj hcur).2).1
            simp only [SemidirectC3.one_trans, ZMod.val_zero]
            simpa only [hk31] using h
          have he0 : (liftedGroup B c hvalid 32 (le_refl _)).exp.val =
              (1 : SemidirectC3 (zmodScalarAction p ω hcube)).exp.val := by
            have h := (Prod.mk.inj (Prod.mk.inj hcur).2).2
            simp only [SemidirectC3.one_exp, ZMod.val_zero]
            simpa only [hk31] using h
          apply SemidirectC3.ext
          · exact ZMod.val_injective p ht0
          · exact ZMod.val_injective 3 he0
        · intro i j hij
          have henc : encVert (vert i) = encVert (vert j) := congrArg encVert hij
          exact Fin.ext (hinj i.val j.val (by omega) (by omega) henc)
      | succ fuel' =>
        simp only [beq_iff_eq, Nat.succ_ne_zero, ite_false] at hb
        have hk1_lt : k + 1 < 32 := by omega
        by_cases hcont : acc.contains
            (walkVert walkBits (k + 1),
             (liftedGroup B c hvalid (k + 1) (by omega)).trans.val,
             (liftedGroup B c hvalid (k + 1) (by omega)).exp.val) = true
        · rw [hcont] at hb; simp at hb
        · have hcf : acc.contains
              (walkVert walkBits (k + 1),
               (liftedGroup B c hvalid (k + 1) (by omega)).trans.val,
               (liftedGroup B c hvalid (k + 1) (by omega)).exp.val) = false :=
            Bool.eq_false_iff.2 hcont
          simp only [hcf, Bool.false_eq_true, ite_false] at hb
          have hnotmem : (walkVert walkBits (k + 1),
              (liftedGroup B c hvalid (k + 1) (by omega)).trans.val,
              (liftedGroup B c hvalid (k + 1) (by omega)).exp.val) ∉ acc := by
            intro hm; exact hcont (List.contains_iff_mem.2 hm)
          refine ih (k + 1) (by omega) (by omega)
            ((walkVert walkBits (k + 1),
              (liftedGroup B c hvalid (k + 1) (by omega)).trans.val,
              (liftedGroup B c hvalid (k + 1) (by omega)).exp.val) :: acc)
            ?_ ?_ ?_
          · intro t ht
            by_cases htk : t ≤ k
            · exact List.mem_cons_of_mem _ (hmem t htk)
            · have hteq : t = k + 1 := by omega
              subst hteq
              exact List.mem_cons_self
          · intro t₁ t₂ h1 h2 heq
            by_cases ht1 : t₁ ≤ k <;> by_cases ht2 : t₂ ≤ k
            · exact hinj t₁ t₂ ht1 ht2 heq
            · have ht2eq : t₂ = k + 1 := by omega
              subst ht2eq
              dsimp only [encVert] at heq
              exact absurd (heq ▸ hmem t₁ ht1) hnotmem
            · have ht1eq : t₁ = k + 1 := by omega
              subst ht1eq
              dsimp only [encVert] at heq
              exact absurd (heq.symm ▸ hmem t₂ ht2) hnotmem
            · omega
          · exact hb
  have ⟨hclose, hinj⟩ := hgo 32 0 rfl (by omega) [(walkVert walkBits 0, 0, 0)]
    (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      simp only [encVert, liftedGroup, SemidirectC3.one_trans, SemidirectC3.one_exp, ZMod.val_zero]
      exact List.mem_singleton.2 rfl)
    (fun t₁ t₂ h1 h2 _ => by omega)
    (by
      simpa only [encVert, liftedGroup, SemidirectC3.one_trans, SemidirectC3.one_exp, ZMod.val_zero]
        using hbuild)
  exact ⟨by omega, vert, hinj, liftedVert_closes B c hvalid hclose⟩

/-! ## Pure-kernel verification of both connected sharpness witnesses -/

def sharpK33Walk32 : ℕ := 32989888049184060116381861472
def sharpQ3Walk32 : ℕ := 16719118875086409279344542416

theorem sharpK33_mitm_4 : noShortCycleMITM .k33 139 42 1 sharpK33A 2 = true := by decide +kernel
theorem sharpK33_mitm_8 : noShortCycleMITM .k33 139 42 1 sharpK33A 4 = true := by decide +kernel
theorem sharpK33_mitm_16 : noShortCycleMITM .k33 139 42 1 sharpK33A 8 = true := by decide +kernel
theorem sharpK33_walk32_ok :
    checkSharp32Cycle .k33 139 42 1 sharpK33A sharpK33Walk32 = true := by decide +kernel

theorem sharpQ3_mitm_4 : noShortCycleMITM .q3 103 46 36 sharpQ3A 2 = true := by decide +kernel
theorem sharpQ3_mitm_8 : noShortCycleMITM .q3 103 46 36 sharpQ3A 4 = true := by decide +kernel
theorem sharpQ3_mitm_16 : noShortCycleMITM .q3 103 46 36 sharpQ3A 8 = true := by decide +kernel
theorem sharpQ3_walk32_ok :
    checkSharp32Cycle .q3 103 46 36 sharpQ3A sharpQ3Walk32 = true := by decide +kernel

theorem sharpK33_no_4 : ¬ HasSimpleCycle sharpK33Graph.Adj 4 :=
  noShortCycleMITM_sound .k33 k33_sharp_cube sharpK33A (by omega) sharpK33_mitm_4

theorem sharpK33_no_8 : ¬ HasSimpleCycle sharpK33Graph.Adj 8 :=
  noShortCycleMITM_sound .k33 k33_sharp_cube sharpK33A (by omega) sharpK33_mitm_8

theorem sharpK33_no_16 : ¬ HasSimpleCycle sharpK33Graph.Adj 16 :=
  noShortCycleMITM_sound .k33 k33_sharp_cube sharpK33A (by omega) sharpK33_mitm_16

theorem sharpK33_has_32 : HasSimpleCycle sharpK33Graph.Adj 32 :=
  checkSharp32Cycle_sound .k33 k33_sharp_cube sharpK33A sharpK33Walk32 sharpK33_walk32_ok

theorem sharpQ3_no_4 : ¬ HasSimpleCycle sharpQ3Graph.Adj 4 :=
  noShortCycleMITM_sound .q3 q3_sharp_cube sharpQ3A (by omega) sharpQ3_mitm_4

theorem sharpQ3_no_8 : ¬ HasSimpleCycle sharpQ3Graph.Adj 8 :=
  noShortCycleMITM_sound .q3 q3_sharp_cube sharpQ3A (by omega) sharpQ3_mitm_8

theorem sharpQ3_no_16 : ¬ HasSimpleCycle sharpQ3Graph.Adj 16 :=
  noShortCycleMITM_sound .q3 q3_sharp_cube sharpQ3A (by omega) sharpQ3_mitm_16

theorem sharpQ3_has_32 : HasSimpleCycle sharpQ3Graph.Adj 32 :=
  checkSharp32Cycle_sound .q3 q3_sharp_cube sharpQ3A sharpQ3Walk32 sharpQ3_walk32_ok

end EGLinearC3
