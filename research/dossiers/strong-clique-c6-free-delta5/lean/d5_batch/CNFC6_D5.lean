/-
  `CNFC6_D5.lean`: Critique-approved CNF encoding definitions and DIMACS validity proofs
  for `Δ = 5, T = 16` (`C6`-free strong clique batch).

  Uses strictly critique-approved components (`D5_NEXT_PLAN.md §2.1`):
  - Base `cnfGen n r0 D T` (`l149/CNF.lean`)
  - `profileUnitClauses` & `b1ZeroClauses` (`l149/CNF6.lean`)
  - Lightweight min-degree `atLeastSeq (degLits n r0 u) (max 1 (r0 - D))` (`l149/CNF.lean`)
  - Generative anchor-edge `C6` tuples (`T1`, `T2a`, `T2b`) + residual `extraCuts`
    filtered via `List.filter (validC6Tuple n)` (`List.all_filter`, zero kernel `decide`)
  - NO `(b3)`, NO `(a2)`, NO `CNF6` budget blocks, NO SMS.
-/

import CNFC6
import ProfileSortD5

namespace Erdos149

/-! ### 1. Profile Unit Clauses & `r₀ = 2Δ` Triangle-Free Clauses (from `l149/CNF6.lean`) -/

/-- Unit clauses fixing `e(0, s)` and `e(1, s)` according to profile `(k11, k10, k01)`. -/
def profileUnitClausesD5 (n k11 k10 k01 : ℕ) : CNF :=
  ((List.range k11).flatMap fun i =>
    [[eLit n 0 (2 + i)], [eLit n 1 (2 + i)]]) ++
  ((List.range k10).flatMap fun i =>
    [[eLit n 0 (2 + k11 + i)], [-(eLit n 1 (2 + k11 + i))]]) ++
  ((List.range k01).flatMap fun i =>
    [[-(eLit n 0 (2 + k11 + k10 + i))], [eLit n 1 (2 + k11 + k10 + i)]])

/-- Common neighbors `w` for pair `(u, v)` not adjacent-to-0/1-excluded when in `O`. -/
def commonNbrsD5 (n r0 u v : ℕ) : List ℕ :=
  (List.range n).filter fun w =>
    w ≠ u ∧ w ≠ v ∧ !((u < 2 && r0 ≤ w) || (v < 2 && r0 ≤ w))

/-- Direct B1 triangle-free clauses at `δ₀ = 0` (`r₀ = 2Δ`): `c(u,v) → ¬(e(u,w) ∧ e(v,w))`. -/
def b1ZeroClausesD5 (n r0 : ℕ) : CNF :=
  (cpairs n r0).flatMap fun (u, v) =>
    (commonNbrsD5 n r0 u v).map fun w =>
      [-(cLit n u v), -(eLit n u w), -(eLit n v w)]

lemma profileUnitClausesD5_valid {n r0 k11 k10 k01 : ℕ}
    (hr₀ : 2 ≤ r0) (hr₀_le : r0 ≤ n) (hsum : k11 + k10 + k01 = r0 - 2) :
    ValidCNF (baseTop n) (profileUnitClausesD5 n k11 k10 k01) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  intro c hc
  unfold profileUnitClausesD5 at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro l hl <;> simp only [List.mem_singleton] at hl <;> subst hl
    · exact eLit_valid h0 (by omega)
    · exact eLit_valid h1 (by omega)
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro l hl <;> simp only [List.mem_singleton] at hl <;> subst hl
    · exact eLit_valid h0 (by omega)
    · exact (eLit_valid h1 (by omega)).neg
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro l hl <;> simp only [List.mem_singleton] at hl <;> subst hl
    · exact (eLit_valid h0 (by omega)).neg
    · exact eLit_valid h1 (by omega)

lemma b1ZeroClausesD5_valid {n r0 : ℕ} (hr₀_le : r0 ≤ n) :
    ValidCNF (baseTop n) (b1ZeroClausesD5 n r0) := by
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨⟨u, v⟩, huv, hc⟩
  have ⟨hu, _, hv⟩ := mem_cpairs_iff.mp huv
  rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
  have hw' : w < n := List.mem_range.mp (List.mem_filter.mp hw).1
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact (cLit_valid (by omega) hv).neg
  · exact (eLit_valid (by omega) hw').neg
  · exact (eLit_valid hv hw').neg

/-! ### 2. Generative Anchor-Edge `C6` Tuples (`T1 + T2a + T2b`) -/

/-- Unsplit anchor-edge `C6` tuples (`Type 1`, and optionally `Type 2a`), valid for all profiles of `(n, r0)`.
    (`Type 2b` is always empty for `r0 ≤ 6` since `|S \ {a, b}| ≤ 2 < 3`.) -/
def unsplitAnchorC6Tuples (n r0 : ℕ) (useT2a : Bool) : List C6Tuple :=
  let sVerts := (List.range (r0 - 2)).map (2 + ·)
  let oVerts := (List.range (n - r0)).map (r0 + ·)
  let soVerts := (List.range (n - 2)).map (2 + ·)
  let t1 := sVerts.flatMap fun a =>
    sVerts.flatMap fun b =>
      if a == b then []
      else soVerts.flatMap fun u =>
        if u == a || u == b then []
        else soVerts.flatMap fun v =>
          if v == a || v == b || v == u then []
          else [(0, a, u, v, b, 1)]
  let t2a :=
    if useT2a then
      ([0, 1] : List ℕ).flatMap fun z =>
        (orderedPairs sVerts).flatMap fun (a, b) =>
          oVerts.flatMap fun o1 =>
            oVerts.flatMap fun o2 =>
              if o2 == o1 then []
              else oVerts.flatMap fun o3 =>
                if o3 == o1 || o3 == o2 then []
                else [(z, a, o1, o2, o3, b)]
    else []
  t1 ++ t2a

/-- Profile-specific anchor-edge `C6` tuples (`Type 1`, optional `Type 2a`, and `Type 2b`)
    for profile `(k11, k10, k01)` with `S11 = [2, 2+k11)`, `S10 = [2+k11, 2+k11+k10)`,
    `S01 = [2+k11+k10, r0)`. -/
def profAnchorC6Tuples (n r0 k11 k10 k01 : ℕ) (useT2a : Bool) : List C6Tuple :=
  let s11 := (List.range k11).map (2 + ·)
  let s10 := (List.range k10).map (2 + k11 + ·)
  let s01 := (List.range k01).map (2 + k11 + k10 + ·)
  let n0 := s11 ++ s10
  let n1 := s11 ++ s01
  let sVerts := (List.range (r0 - 2)).map (2 + ·)
  let oVerts := (List.range (n - r0)).map (r0 + ·)
  let soVerts := (List.range (n - 2)).map (2 + ·)
  let t1 := n0.flatMap fun a0 =>
    n1.flatMap fun a1 =>
      if a0 == a1 then []
      else soVerts.flatMap fun u =>
        if u == a0 || u == a1 then []
        else soVerts.flatMap fun v =>
          if v == a0 || v == a1 || v == u then []
          else [(0, a0, u, v, a1, 1)]
  let t2a :=
    if useT2a then
      ([(0, n0), (1, n1)] : List (ℕ × List ℕ)).flatMap fun (z, nz) =>
        (orderedPairs nz).flatMap fun (a, b) =>
          oVerts.flatMap fun o1 =>
            oVerts.flatMap fun o2 =>
              if o2 == o1 then []
              else oVerts.flatMap fun o3 =>
                if o3 == o1 || o3 == o2 then []
                else [(z, a, o1, o2, o3, b)]
    else []
  let t2b :=
    ([(0, n0), (1, n1)] : List (ℕ × List ℕ)).flatMap fun (z, nz) =>
      (orderedPairs nz).flatMap fun (a, b) =>
        let rem := sVerts.filter fun s => s != a && s != b
        rem.flatMap fun s1 =>
          rem.flatMap fun s2 =>
            if s2 == s1 then []
            else rem.flatMap fun s3 =>
              if s3 == s1 || s3 == s2 then []
              else [(z, a, s1, s2, s3, b)]
  t1 ++ t2a ++ t2b

/-! ### 3. Critique-Approved Leaf Modes & Full `cnfD5` Encoding -/

inductive LeafMode where
  | unsplit (useT2a : Bool) : LeafMode
  | light (k11 k10 k01 : ℕ) (useT2a : Bool) : LeafMode
  | r10Light : LeafMode
  deriving DecidableEq, Repr

structure LeafD5 where
  n : ℕ
  r0 : ℕ
  mode : LeafMode
  extraCuts : List C6Tuple
  deriving DecidableEq, Repr

/-- Lightweight profile-split base CNF: `cnfGen + profileUnitClauses + min-degree ≥ max 1 (r0 - D)`. -/
def lightBaseCNF (n r0 D T k11 k10 k01 : ℕ) : CNF × ℕ :=
  let (baseCl, baseTop0) := cnfGen n r0 D T
  let dMin := max 1 (r0 - D)
  let degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range n).map fun u => fun top => atLeastSeq (degLits n r0 u) dMin top
  let (minDegCl, nextTop) := chainBlocks degBlocks baseTop0
  (baseCl ++ profileUnitClausesD5 n k11 k10 k01 ++ minDegCl, nextTop)

/-- `r₀ = 2Δ` lightweight CNF: `lightBaseCNF` at `(0, D-1, D-1)` + `b1ZeroClausesD5`. -/
def r10LightBaseCNF (n D T : ℕ) : CNF × ℕ :=
  let r0 := 2 * D
  let (cl, nextTop) := lightBaseCNF n r0 D T 0 (D - 1) (D - 1)
  (cl ++ b1ZeroClausesD5 n r0, nextTop)

def anchorC6Tuples (p : LeafD5) : List C6Tuple :=
  match p.mode with
  | LeafMode.unsplit useT2a => unsplitAnchorC6Tuples p.n p.r0 useT2a
  | LeafMode.light k11 k10 k01 useT2a => profAnchorC6Tuples p.n p.r0 k11 k10 k01 useT2a
  | LeafMode.r10Light => profAnchorC6Tuples p.n p.r0 0 4 4 true

def cnfD5Gen (p : LeafD5) (D T : ℕ) : CNF × ℕ :=
  let (baseCl, nextTop) :=
    match p.mode with
    | LeafMode.unsplit _ => cnfGen p.n p.r0 D T
    | LeafMode.light k11 k10 k01 _ => lightBaseCNF p.n p.r0 D T k11 k10 k01
    | LeafMode.r10Light => r10LightBaseCNF p.n D T
  let allCuts := (anchorC6Tuples p ++ p.extraCuts).filter (validC6Tuple p.n)
  (baseCl ++ c6CutClauses p.n allCuts, nextTop)

def cnfD5 (p : LeafD5) : CNF :=
  (cnfD5Gen p 5 16).1

def cnfD5NumVars (p : LeafD5) : ℕ :=
  (cnfD5Gen p 5 16).2 - 1

/-! ### 4. DIMACS Literal Validity (`cnfD5Gen_valid` & `cnfD5_valid`) -/

lemma filter_validC6Tuple_all (n : ℕ) (cuts : List C6Tuple) :
    (cuts.filter (validC6Tuple n)).all (validC6Tuple n) = true := by
  rw [List.all_eq_true]
  intro t ht
  exact (List.mem_filter.mp ht).2

lemma lightBaseCNF_valid {n r0 D T k11 k10 k01 : ℕ}
    (hr₀_ge : 2 ≤ r0) (hr₀_le : r0 ≤ n) (hsum : k11 + k10 + k01 = r0 - 2) :
    baseTop n ≤ (lightBaseCNF n r0 D T k11 k10 k01).2 ∧
    ValidCNF (lightBaseCNF n r0 D T k11 k10 k01).2 (lightBaseCNF n r0 D T k11 k10 k01).1 := by
  unfold lightBaseCNF
  dsimp only
  have ⟨hbase_le, hbase_val⟩ := cnfGen_valid (n := n) (r₀ := r0) (D := D) (T := T) hr₀_ge hr₀_le
  set baseTop0 := (cnfGen n r0 D T).2
  set dMin := max 1 (r0 - D)
  set degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range n).map fun u => fun top => atLeastSeq (degLits n r0 u) dMin top
  have hblock_val : ∀ (blocks : List (ℕ → CNF × ℕ)) (top : ℕ), baseTop n ≤ top →
      (∀ b ∈ blocks, ∀ t, baseTop n ≤ t → t ≤ (b t).2 ∧ ValidCNF (b t).2 (b t).1) →
      top ≤ (chainBlocks blocks top).2 ∧ ValidCNF (chainBlocks blocks top).2 (chainBlocks blocks top).1 := by
    intro blocks
    induction blocks with
    | nil => intro top _ _; exact ⟨le_rfl, fun c hc => by simp [chainBlocks] at hc⟩
    | cons b bs ih =>
      intro top htop hb
      have ⟨ht1, hv1⟩ := hb b (by simp) top htop
      have ⟨ht2, hv2⟩ := ih (b top).2 (le_trans htop ht1)
        (fun b' hb' => hb b' (List.mem_cons_of_mem b hb'))
      refine ⟨le_trans ht1 ht2, ?_⟩
      dsimp only [chainBlocks]
      exact (hv1.mono ht2).append hv2
  have hdeg := hblock_val degBlocks baseTop0 hbase_le (by
    intro b hb t ht
    have ht1 : 1 ≤ t := by unfold baseTop at ht; omega
    rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
    have hu' : u < n := List.mem_range.mp hu
    exact ⟨atLeastSeq_base_le _ _ _,
      atLeastSeq_valid ht1 (fun l hl => (degLits_valid hu' l hl).mono ht)⟩)
  have hnext_ge : baseTop n ≤ (chainBlocks degBlocks baseTop0).2 :=
    le_trans hbase_le hdeg.1
  have hprof_val : ValidCNF (baseTop n) (profileUnitClausesD5 n k11 k10 k01) :=
    profileUnitClausesD5_valid hr₀_ge hr₀_le hsum
  refine ⟨hnext_ge, ?_⟩
  exact (((hbase_val.mono hdeg.1).append (hprof_val.mono hnext_ge)).append hdeg.2)

lemma r10LightBaseCNF_valid {n D T : ℕ} (hD : 1 ≤ D) (hr₀_le : 2 * D ≤ n) :
    baseTop n ≤ (r10LightBaseCNF n D T).2 ∧
    ValidCNF (r10LightBaseCNF n D T).2 (r10LightBaseCNF n D T).1 := by
  unfold r10LightBaseCNF
  dsimp only
  have ⟨hle, hval⟩ := lightBaseCNF_valid (n := n) (r0 := 2 * D) (D := D) (T := T)
    (k11 := 0) (k10 := D - 1) (k01 := D - 1) (by omega) hr₀_le (by omega)
  have hb1z := (b1ZeroClausesD5_valid hr₀_le).mono hle
  exact ⟨hle, hval.append hb1z⟩

def ValidLeafMode (r0 D : ℕ) : LeafMode → Prop
  | LeafMode.unsplit _ => True
  | LeafMode.light k11 k10 k01 _ => k11 + k10 + k01 = r0 - 2
  | LeafMode.r10Light => r0 = 2 * D

theorem cnfD5Gen_valid {p : LeafD5} {D T : ℕ}
    (hD : 1 ≤ D) (hr₀_ge : 2 ≤ p.r0) (hr₀_le : p.r0 ≤ p.n)
    (hmode : ValidLeafMode p.r0 D p.mode) :
    baseTop p.n ≤ (cnfD5Gen p D T).2 ∧
    ValidCNF (cnfD5Gen p D T).2 (cnfD5Gen p D T).1 := by
  unfold cnfD5Gen
  dsimp only
  have hcuts_val : ValidCNF (baseTop p.n)
      (c6CutClauses p.n ((anchorC6Tuples p ++ p.extraCuts).filter (validC6Tuple p.n))) :=
    c6CutClauses_valid (filter_validC6Tuple_all p.n (anchorC6Tuples p ++ p.extraCuts))
  cases hm : p.mode with
  | unsplit useT2a =>
    have ⟨hle, hval⟩ := cnfGen_valid (n := p.n) (r₀ := p.r0) (D := D) (T := T) hr₀_ge hr₀_le
    exact ⟨hle, hval.append (hcuts_val.mono hle)⟩
  | light k11 k10 k01 useT2a =>
    rw [hm] at hmode
    have hsum : k11 + k10 + k01 = p.r0 - 2 := hmode
    have ⟨hle, hval⟩ := lightBaseCNF_valid (n := p.n) (r0 := p.r0) (D := D) (T := T)
      hr₀_ge hr₀_le hsum
    exact ⟨hle, hval.append (hcuts_val.mono hle)⟩
  | r10Light =>
    rw [hm] at hmode
    have hr : p.r0 = 2 * D := hmode
    have ⟨hle, hval⟩ := r10LightBaseCNF_valid (n := p.n) (D := D) (T := T) hD (hr ▸ hr₀_le)
    exact ⟨hle, hval.append (hcuts_val.mono hle)⟩

theorem cnfD5_valid {p : LeafD5}
    (hr₀_ge : 2 ≤ p.r0) (hr₀_le : p.r0 ≤ p.n)
    (hmode : ValidLeafMode p.r0 5 p.mode) :
    ValidCNF (cnfD5NumVars p + 1) (cnfD5 p) := by
  have ⟨hle, hval⟩ := cnfD5Gen_valid (p := p) (D := 5) (T := 16) (by omega) hr₀_ge hr₀_le hmode
  have hpos : 1 ≤ (cnfD5Gen p 5 16).2 := by unfold baseTop at hle; omega
  have heq : cnfD5NumVars p + 1 = (cnfD5Gen p 5 16).2 := by
    unfold cnfD5NumVars; omega
  unfold cnfD5
  rw [heq]
  exact hval

#print axioms profileUnitClausesD5_valid
#print axioms b1ZeroClausesD5_valid
#print axioms lightBaseCNF_valid
#print axioms r10LightBaseCNF_valid
#print axioms cnfD5Gen_valid
#print axioms cnfD5_valid

end Erdos149
