import MathProofs.A5Lifts.Group
import MathProofs.ErdosGyarfas.LinearC3.VoltageLift

/-!
# Checking a cycle on a partially labelled base

One field of the certificate is a full lifted vertex (base times 64 plus sheet).
The checker rejects any use of a chord still awaiting a label.
-/
namespace A5Lifts
open EGLinearC3

abbrev Labels (B : BaseKind) := Fin B.numChords → A
abbrev Vertex (B : BaseKind) := Fin B.numVerts × A

def lift (B : BaseKind) (c : Labels B) : SimpleGraph (Vertex B) :=
  voltageLift B.graph (gaugedVoltage B c) (gaugedVoltage_symm B c)

def labels (B : BaseKind) (xs : List ℕ) : Labels B :=
  fun i => elem (xs[i.val]?.getD 0)

def Agrees {B : BaseKind} (c : Labels B) (xs : List ℕ) : Prop :=
  ∀ i : Fin B.numChords, i.val < xs.length → c i = labels B xs i

/-- A return value of 60 signals a missing or invalid chord. -/
def step (B : BaseKind) (xs : List ℕ) (u t v : ℕ) : ℕ :=
  match B.chordLookup u v with
  | none => t
  | some (i, fwd) =>
    match xs[i]? with
    | none => 60
    | some a => if a < 60 then mul t (if fwd then a else rev a) else 60

private theorem chordIdxFin_eq_none {B : BaseKind} {u v : ℕ}
    (h : B.chordIdxOrdered u v = none) : B.chordIdxFin u v = none := by
  unfold BaseKind.chordIdxFin
  split
  · rename_i i hi; rw [h] at hi; cases hi
  · rfl

private theorem chordIdxFin_eq_some {B : BaseKind} {u v idx : ℕ}
    (h : B.chordIdxOrdered u v = some idx) :
    B.chordIdxFin u v = some ⟨idx, BaseKind.chordIdxOrdered_lt h⟩ := by
  unfold BaseKind.chordIdxFin
  split
  · rename_i i hi
    rw [h] at hi
    cases hi
    rfl
  · rename_i hi; rw [h] at hi; cases hi

private theorem at_chord {B : BaseKind} {c : Labels B} {xs : List ℕ}
    (hc : Agrees c xs) {i : Fin B.numChords} {a : ℕ} (h : xs[i.val]? = some a) :
    c i = elem a := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  rw [hc i hi, labels, h]
  rfl

theorem step_sound {B : BaseKind} {c : Labels B} {xs : List ℕ} (hc : Agrees c xs)
    {u v : Fin B.numVerts} {t : ℕ} (ht : t < 60) (hs : step B xs u t v < 60) :
    elem (step B xs u t v) = elem t * gaugedVoltage B c u v := by
  unfold step BaseKind.chordLookup at hs ⊢
  unfold gaugedVoltage
  by_cases ho : u.val < v.val
  · simp only [ho, ↓reduceIte] at hs ⊢
    cases h : B.chordIdxOrdered u v with
    | none => simp [chordIdxFin_eq_none h]
    | some i =>
      let j : Fin B.numChords := ⟨i, BaseKind.chordIdxOrdered_lt h⟩
      rw [chordIdxFin_eq_some h]
      cases he : xs[i]? with
      | none => simp [h, he] at hs
      | some a =>
        by_cases ha : a < 60
        · have hj := at_chord hc (i := j) he
          simp only [j] at hj
          simp [he, ha, elem_mul ht ha, hj]
        · simp [h, he, ha] at hs
  · simp only [ho, ↓reduceIte] at hs ⊢
    cases h : B.chordIdxOrdered v u with
    | none => simp [chordIdxFin_eq_none h]
    | some i =>
      let j : Fin B.numChords := ⟨i, BaseKind.chordIdxOrdered_lt h⟩
      rw [chordIdxFin_eq_some h]
      cases he : xs[i]? with
      | none => simp [h, he] at hs
      | some a =>
        by_cases ha : a < 60
        · have hj := at_chord hc (i := j) he
          simp only [j] at hj
          simp [he, ha, elem_mul ht (rev_lt ha), elem_rev ha, hj]
        · simp [h, he, ha] at hs

def edge (B : BaseKind) (xs : List ℕ) (x y : ℕ) : Bool :=
  B.adjBool (x / 64) (y / 64) && (x % 64 < 60) && (y % 64 < 60) &&
    (step B xs (x / 64) (x % 64) (y / 64) == y % 64)

def Good (B : BaseKind) (x : ℕ) := x / 64 < B.numVerts ∧ x % 64 < 60

def unpack (B : BaseKind) (x : ℕ) (h : Good B x) : Vertex B :=
  (⟨x / 64, h.1⟩, elem (x % 64))

theorem unpack_inj {B : BaseKind} {x y : ℕ} {hx : Good B x} {hy : Good B y}
    (h : unpack B x hx = unpack B y hy) : x = y := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hq : x / 64 = y / 64 := congrArg Fin.val h1
  have hr := elem_inj hx.2 hy.2 h2
  omega

theorem edge_sound {B : BaseKind} {c : Labels B} {xs : List ℕ}
    (hc : Agrees c xs) {x y : ℕ} (hx : Good B x) (hy : Good B y) (he : edge B xs x y) :
    (lift B c).Adj (unpack B x hx) (unpack B y hy) := by
  simp only [edge, Bool.and_eq_true, beq_iff_eq] at he
  let u : Fin B.numVerts := ⟨x / 64, hx.1⟩
  let v : Fin B.numVerts := ⟨y / 64, hy.1⟩
  refine ⟨(B.adjBool_eq_true_iff u v).mp he.1.1.1, ?_⟩
  change elem (y % 64) = elem (x % 64) * gaugedVoltage B c u v
  rw [← he.2]
  exact step_sound (u := u) (v := v) hc hx.2 (lt_of_eq_of_lt he.2 hy.2)

def field (w i : ℕ) : ℕ := (w >>> (9 * i)) % 512

def distinct (w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | i + 1, seen =>
    let x := field w i
    !seen.testBit x && distinct w i (seen ||| (1 <<< x))

private theorem fresh {w n seen : ℕ} (h : distinct w n seen = true) :
    ∀ i < n, seen.testBit (field w i) = false := by
  induction n generalizing seen with
  | zero => simp
  | succ n ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro i hi
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
    · have e := ih h.2 i hi
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at e
      exact e.1
    · exact h.1

private theorem uniqueField {w n seen : ℕ} (h : distinct w n seen = true) :
    ∀ i j, i < j → j < n → field w i ≠ field w j := by
  induction n generalizing seen with
  | zero => simp
  | succ n ih =>
    have ht := (Bool.and_eq_true_iff.mp h).2
    intro i j hij hj he
    obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
    · exact ih ht i j hij hj he
    · have hf := fresh ht i hij
      simp [he, Nat.testBit_shiftLeft] at hf

/-- The low fields give the actual lifted vertices. -/
def checkWalk (B : BaseKind) (xs : List ℕ) (n w : ℕ) : Bool :=
  distinct w n 0 && every n (fun i => edge B xs (field w i) (field w ((i+1)%n)))

theorem checkWalk_sound {B : BaseKind} {c : Labels B} {xs : List ℕ}
    (hc : Agrees c xs) {n w : ℕ} (hn : 3 ≤ n) (h : checkWalk B xs n w = true) :
    HasSimpleCycle (lift B c).Adj n := by
  obtain ⟨hd, he⟩ := Bool.and_eq_true_iff.mp h
  have hv (i : Fin n) : Good B (field w i) := by
    have e := every_iff.mp he i i.isLt
    simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨BaseKind.adjBool_lt_left e.1.1.1, e.1.1.2⟩
  refine ⟨hn, fun i => unpack B _ (hv i), ?_, fun i =>
    edge_sound hc (hv i) (hv (EGLinearC3.next i)) (every_iff.mp he i i.isLt)⟩
  intro i j hij
  have e := unpack_inj hij
  exact Fin.ext (le_antisymm (le_of_not_gt fun hlt => uniqueField hd _ _ hlt i.isLt e.symm)
    (le_of_not_gt fun hlt => uniqueField hd _ _ hlt j.isLt e))

end A5Lifts
