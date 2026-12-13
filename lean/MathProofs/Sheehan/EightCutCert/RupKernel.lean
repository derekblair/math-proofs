/-!
# Pure-Kernel Static-`Oct4` RUP Refutation Checker (`EightCutCert.RupKernel`)

A zero-dependency, zero-axiom reflective checker for pure Reverse Unit Propagation (RUP)
refutations over up to 512 Boolean variables (`Oct3 Tri`) and up to 4,096 clauses stored in
a static depth-4 8-ary tree (`Oct4 (List Nat)`).

Because the entire clause table (core clauses followed by derived RUP clauses) is static,
every derived step `idx` is checked independently with `O(1)` tree lookups (`get3`/`get4`)
and zero mutation of the clause database, allowing pure Lean kernel reduction (`rfl`) with
zero `native_decide` and zero `set_option` overrides.
-/

namespace Sheehan
namespace EightCutCert

/-- Three-valued variable assignment in a partial RUP trail. -/
inductive Tri where
  | u
  | t
  | f
  deriving DecidableEq

/-- Fixed-arity 8-way node for `O(1)` kernel-reducible indexed lookup and update. -/
inductive Oct (α : Type) where
  | mk (a0 a1 a2 a3 a4 a5 a6 a7 : α)

abbrev Oct2 (α : Type) := Oct (Oct α)
abbrev Oct3 (α : Type) := Oct (Oct2 α)
abbrev Oct4 (α : Type) := Oct (Oct3 α)

def Oct.get {α : Type} (o : Oct α) (i : Nat) : α :=
  match o with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

def Oct.set {α : Type} (o : Oct α) (i : Nat) (v : α) : Oct α :=
  match o with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match i with
    | 0 => .mk v a1 a2 a3 a4 a5 a6 a7
    | 1 => .mk a0 v a2 a3 a4 a5 a6 a7
    | 2 => .mk a0 a1 v a3 a4 a5 a6 a7
    | 3 => .mk a0 a1 a2 v a4 a5 a6 a7
    | 4 => .mk a0 a1 a2 a3 v a5 a6 a7
    | 5 => .mk a0 a1 a2 a3 a4 v a6 a7
    | 6 => .mk a0 a1 a2 a3 a4 a5 v a7
    | _ => .mk a0 a1 a2 a3 a4 a5 a6 v

def get3 {α : Type} (t : Oct3 α) (i : Nat) : α :=
  ((t.get (i / 64)).get ((i / 8) % 8)).get (i % 8)

def set3 {α : Type} (t : Oct3 α) (i : Nat) (v : α) : Oct3 α :=
  let i0 := i / 64
  let i1 := (i / 8) % 8
  let i2 := i % 8
  let s0 := t.get i0
  let s1 := s0.get i1
  t.set i0 (s0.set i1 (s1.set i2 v))

def get4 {α : Type} (t : Oct4 α) (i : Nat) : α :=
  get3 (t.get (i / 512)) (i % 512)

def emptyOct {α : Type} (x : α) : Oct α := .mk x x x x x x x x
def eOct1 : Oct (List Nat) := emptyOct []
def eOct2 : Oct2 (List Nat) := emptyOct eOct1
def eOct3 : Oct3 (List Nat) := emptyOct eOct2

def emptyAssign : Oct3 Tri := emptyOct (emptyOct (emptyOct Tri.u))

/-! ### Semantics of literals and clauses -/

/-- Positive literal for variable `v` is `2 * v`; negative literal `¬v` is `2 * v + 1`. -/
def evalLit (σ : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 == 0 then σ (l / 2) else !(σ (l / 2))

def evalClause (σ : Nat → Bool) : List Nat → Bool
  | [] => false
  | l :: ls => evalLit σ l || evalClause σ ls

def litEval (A : Oct3 Tri) (l : Nat) : Tri :=
  match get3 A (l / 2) with
  | .u => .u
  | .t => if l % 2 == 0 then .t else .f
  | .f => if l % 2 == 0 then .f else .t

def setLitTrue (A : Oct3 Tri) (l : Nat) : Oct3 Tri :=
  set3 A (l / 2) (if l % 2 == 0 then .t else .f)

def setLitFalse (A : Oct3 Tri) (l : Nat) : Oct3 Tri :=
  set3 A (l / 2) (if l % 2 == 0 then .f else .t)

inductive AssumeRes where
  | taut
  | ok (A : Oct3 Tri)
  | fail

def assumeNeg (A : Oct3 Tri) : List Nat → AssumeRes
  | [] => .ok A
  | l :: ls =>
    if l < 1024 then
      match litEval A l with
      | .t => .taut
      | .f => assumeNeg A ls
      | .u => assumeNeg (setLitFalse A l) ls
    else .fail

inductive PropRes where
  | conflict
  | unit (A : Oct3 Tri)
  | fail

def scanClause (A : Oct3 Tri) : Option Nat → List Nat → PropRes
  | none, [] => .conflict
  | some u, [] => .unit (setLitTrue A u)
  | unk, l :: ls =>
    if l < 1024 then
      match litEval A l with
      | .t => .fail
      | .f => scanClause A unk ls
      | .u =>
        match unk with
        | none => scanClause A (some l) ls
        | some _ => .fail
    else .fail

def runHints (db : Oct4 (List Nat)) (bound : Nat) (A : Oct3 Tri) : List Nat → Bool
  | [] => false
  | h :: hs =>
    if h < bound then
      match scanClause A none (get4 db h) with
      | .conflict => true
      | .unit A' => runHints db bound A' hs
      | .fail => false
    else false

def checkStepAt (db : Oct4 (List Nat)) (idx : Nat) (hs : List Nat) : Bool :=
  match assumeNeg emptyAssign (get4 db idx) with
  | .taut => true
  | .fail => false
  | .ok A => runHints db idx A hs

def checkRange (db : Oct4 (List Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | idx, hs :: rest => checkStepAt db idx hs && checkRange db (idx + 1) rest

/-! ### Soundness proofs -/

private theorem oct_get_set_self {α : Type} (o : Oct α) (i : Nat) (v : α) (hi : i < 8) :
    (o.set i v).get i = v := by
  cases o
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private theorem oct_get_set_ne {α : Type} (o : Oct α) (i j : Nat) (v : α)
    (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    (o.set i v).get j = o.get j := by
  cases o
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact False.elim (hne rfl)
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => rfl
  | n + 8, _ => omega
  | _, m + 8 => omega

private theorem get3_set3_self {α : Type} (t : Oct3 α) (i : Nat) (v : α) (hi : i < 512) :
    get3 (set3 t i v) i = v := by
  unfold get3 set3
  have h0 : i / 64 < 8 := by omega
  have h1 : (i / 8) % 8 < 8 := by omega
  have h2 : i % 8 < 8 := by omega
  rw [oct_get_set_self _ _ _ h0, oct_get_set_self _ _ _ h1, oct_get_set_self _ _ _ h2]

private theorem get3_set3_ne {α : Type} (t : Oct3 α) (i j : Nat) (v : α)
    (hi : i < 512) (hj : j < 512) (hne : i ≠ j) :
    get3 (set3 t i v) j = get3 t j := by
  unfold get3 set3
  have hi0 : i / 64 < 8 := by omega
  have hj0 : j / 64 < 8 := by omega
  have hi1 : (i / 8) % 8 < 8 := by omega
  have hj1 : (j / 8) % 8 < 8 := by omega
  have hi2 : i % 8 < 8 := by omega
  have hj2 : j % 8 < 8 := by omega
  by_cases h0 : i / 64 = j / 64
  · rw [h0, oct_get_set_self _ _ _ hj0]
    by_cases h1 : (i / 8) % 8 = (j / 8) % 8
    · rw [h1, oct_get_set_self _ _ _ hj1]
      have h2 : i % 8 ≠ j % 8 := by omega
      exact oct_get_set_ne _ _ _ _ hi2 hj2 h2
    · rw [oct_get_set_ne _ _ _ _ hi1 hj1 h1]
  · rw [oct_get_set_ne _ _ _ _ hi0 hj0 h0]

private theorem oct_get_empty {α : Type} (x : α) (i : Nat) :
    (emptyOct x).get i = x := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

/-- Partial assignment `A` agrees with total Boolean valuation `σ` on all assigned variables `< 512`. -/
def Consistent (σ : Nat → Bool) (A : Oct3 Tri) : Prop :=
  ∀ v, v < 512 →
    match get3 A v with
    | .u => True
    | .t => σ v = true
    | .f => σ v = false

private theorem consistent_empty (σ : Nat → Bool) : Consistent σ emptyAssign := by
  intro v _
  unfold emptyAssign get3
  rw [oct_get_empty, oct_get_empty, oct_get_empty]
  trivial

private theorem litEval_true_sound {σ : Nat → Bool} {A : Oct3 Tri}
    (hA : Consistent σ A) {l : Nat} (hl : l < 1024) (he : litEval A l = .t) :
    evalLit σ l = true := by
  have hv : l / 2 < 512 := by omega
  have hAv := hA (l / 2) hv
  unfold litEval at he
  unfold evalLit
  cases hg : get3 A (l / 2) <;> rw [hg] at he hAv
  · cases he
  · cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    exact hAv
  · cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    exact hAv

private theorem litEval_false_sound {σ : Nat → Bool} {A : Oct3 Tri}
    (hA : Consistent σ A) {l : Nat} (hl : l < 1024) (he : litEval A l = .f) :
    evalLit σ l = false := by
  have hv : l / 2 < 512 := by omega
  have hAv := hA (l / 2) hv
  unfold litEval at he
  unfold evalLit
  cases hg : get3 A (l / 2) <;> rw [hg] at he hAv
  · cases he
  · cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    exact hAv
  · cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    exact hAv

private theorem consistent_setLitTrue {σ : Nat → Bool} {A : Oct3 Tri}
    (hA : Consistent σ A) {l : Nat} (hl : l < 1024) (he : evalLit σ l = true) :
    Consistent σ (setLitTrue A l) := by
  intro v hv
  unfold setLitTrue
  by_cases hEq : l / 2 = v
  · rw [← hEq, get3_set3_self _ _ _ (by omega)]
    unfold evalLit at he
    cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    · exact he
    · exact he
  · rw [get3_set3_ne _ _ _ _ (by omega) hv hEq]
    exact hA v hv

private theorem consistent_setLitFalse {σ : Nat → Bool} {A : Oct3 Tri}
    (hA : Consistent σ A) {l : Nat} (hl : l < 1024) (he : evalLit σ l = false) :
    Consistent σ (setLitFalse A l) := by
  intro v hv
  unfold setLitFalse
  by_cases hEq : l / 2 = v
  · rw [← hEq, get3_set3_self _ _ _ (by omega)]
    unfold evalLit at he
    cases hm : (l % 2 == 0) <;> simp [hm] at he ⊢
    · exact he
    · exact he
  · rw [get3_set3_ne _ _ _ _ (by omega) hv hEq]
    exact hA v hv

private theorem assumeNeg_sound {σ : Nat → Bool} :
    ∀ (c : List Nat) (A : Oct3 Tri),
      Consistent σ A → evalClause σ c = false →
      assumeNeg A c ≠ .taut ∧ ∀ A', assumeNeg A c = .ok A' → Consistent σ A'
  | [], A, hA, _ => And.intro (fun h => nomatch h) (fun A' h => by cases h; exact hA)
  | l :: ls, A, hA, hc => by
    unfold evalClause at hc
    have hl_false : evalLit σ l = false := by
      cases h1 : evalLit σ l <;> simp [h1] at hc ⊢
    have hls_false : evalClause σ ls = false := by
      rw [hl_false] at hc; simpa using hc
    unfold assumeNeg
    by_cases hlt : l < 1024
    · simp only [hlt, ↓reduceIte]
      cases hle : litEval A l
      · exact assumeNeg_sound ls (setLitFalse A l) (consistent_setLitFalse hA hlt hl_false) hls_false
      · have htrue := litEval_true_sound hA hlt hle
        rw [hl_false] at htrue; cases htrue
      · exact assumeNeg_sound ls A hA hls_false
    · simp only [hlt, ↓reduceIte]
      exact And.intro (fun h => nomatch h) (fun _ h => nomatch h)

private theorem scanClause_sound {σ : Nat → Bool} :
    ∀ (h : List Nat) (A : Oct3 Tri) (unk : Option Nat),
      Consistent σ A →
      (∀ u, unk = some u → u < 1024) →
      (match unk with | none => evalClause σ h = true | some u => (evalLit σ u || evalClause σ h) = true) →
      (scanClause A unk h ≠ .conflict) ∧
      (∀ A', scanClause A unk h = .unit A' → Consistent σ A')
  | [], A, none, _, _, hsat => by
    simp [evalClause] at hsat
  | [], A, some u, hA, huk, hsat => by
    simp only [evalClause, Bool.or_false] at hsat
    have hu : u < 1024 := huk u rfl
    exact And.intro (fun hc => nomatch hc) (fun A' hEq => by
      cases hEq; exact consistent_setLitTrue hA hu hsat)
  | l :: ls, A, unk, hA, huk, hsat => by
    unfold scanClause
    by_cases hlt : l < 1024
    · simp only [hlt, ↓reduceIte]
      cases hle : litEval A l
      · cases unk with
        | none =>
          have hsat' : (evalLit σ l || evalClause σ ls) = true := by
            unfold evalClause at hsat; exact hsat
          exact scanClause_sound ls A (some l) hA (fun _ h => by cases h; exact hlt) hsat'
        | some _ =>
          exact And.intro (fun hc => nomatch hc) (fun _ hEq => nomatch hEq)
      · exact And.intro (fun hc => nomatch hc) (fun _ hEq => nomatch hEq)
      · have hl_false : evalLit σ l = false := litEval_false_sound hA hlt hle
        cases unk with
        | none =>
          have hsat' : evalClause σ ls = true := by
            unfold evalClause at hsat; rw [hl_false] at hsat; simpa using hsat
          exact scanClause_sound ls A none hA huk hsat'
        | some u =>
          have hsat' : (evalLit σ u || evalClause σ ls) = true := by
            unfold evalClause at hsat; rw [hl_false] at hsat; simpa using hsat
          exact scanClause_sound ls A (some u) hA huk hsat'
    · simp only [hlt, ↓reduceIte]
      exact And.intro (fun hc => nomatch hc) (fun _ hEq => nomatch hEq)

private theorem runHints_sound {σ : Nat → Bool} {db : Oct4 (List Nat)} {bound : Nat}
    (hdb : ∀ i, i < bound → evalClause σ (get4 db i) = true) :
    ∀ (hs : List Nat) (A : Oct3 Tri), Consistent σ A → runHints db bound A hs = true → False
  | [], _, _, hr => by cases hr
  | h :: hs, A, hA, hr => by
    unfold runHints at hr
    by_cases hlt : h < bound
    · simp only [hlt, ↓reduceIte] at hr
      have hsat : evalClause σ (get4 db h) = true := hdb h hlt
      have hsc := scanClause_sound (get4 db h) A none hA (fun _ heq => by cases heq) hsat
      cases hres : scanClause A none (get4 db h) <;> rw [hres] at hr
      · exact hsc.1 hres
      · exact runHints_sound hdb hs _ (hsc.2 _ hres) hr
      · cases hr
    · simp only [hlt, ↓reduceIte] at hr; cases hr

/-- A single verified RUP step at `idx` preserves satisfaction of the clause database. -/
theorem checkStepAt_sound {σ : Nat → Bool} {db : Oct4 (List Nat)} {idx : Nat} {hs : List Nat}
    (hdb : ∀ i, i < idx → evalClause σ (get4 db i) = true)
    (hchk : checkStepAt db idx hs = true) :
    evalClause σ (get4 db idx) = true := by
  cases hev : evalClause σ (get4 db idx)
  · exfalso
    have hass := assumeNeg_sound (get4 db idx) emptyAssign (consistent_empty σ) hev
    unfold checkStepAt at hchk
    cases hres : assumeNeg emptyAssign (get4 db idx) <;> rw [hres] at hchk
    · exact hass.1 hres
    · exact runHints_sound hdb hs _ (hass.2 _ hres) hchk
    · cases hchk
  · rfl

/-- A verified chunk of consecutive RUP steps extends clause satisfaction across `[start, start + hss.length)`. -/
theorem checkRange_sound {σ : Nat → Bool} {db : Oct4 (List Nat)} :
    ∀ (start : Nat) (hss : List (List Nat)),
      (∀ i, i < start → evalClause σ (get4 db i) = true) →
      checkRange db start hss = true →
      ∀ i, i < start + hss.length → evalClause σ (get4 db i) = true
  | start, [], hdb, _, i, hi => hdb i (by simpa using hi)
  | start, hs :: rest, hdb, hchk, i, hi => by
    unfold checkRange at hchk
    have h1 : checkStepAt db start hs = true := by
      cases h : checkStepAt db start hs <;> simp [h] at hchk ⊢
    have h2 : checkRange db (start + 1) rest = true := by
      rw [h1] at hchk; simpa using hchk
    have hdb' : ∀ j, j < start + 1 → evalClause σ (get4 db j) = true := by
      intro j hj
      by_cases hlt : j < start
      · exact hdb j hlt
      · have hEq : j = start := by omega
        subst hEq
        exact checkStepAt_sound hdb h1
    exact checkRange_sound (start + 1) rest hdb' h2 i (by simp only [List.length_cons] at hi; omega)

/-- If every clause `< totalN` is satisfied and `get4 db (totalN - 1) = []` (with `totalN > 0`),
then no satisfying assignment `σ` exists. -/
theorem empty_clause_absurd {σ : Nat → Bool} {db : Oct4 (List Nat)} {totalN : Nat}
    (hpos : 0 < totalN)
    (hdb : ∀ i, i < totalN → evalClause σ (get4 db i) = true)
    (hempty : get4 db (totalN - 1) = []) : False := by
  have h := hdb (totalN - 1) (by omega)
  rw [hempty] at h
  cases h

end EightCutCert
end Sheehan
