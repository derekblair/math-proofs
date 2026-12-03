module

public import K4D10S.ChordSound

/-!
K4D10Z.Sound — certificate checker for the 9-vertex (3,4) case `Big34_9` with a soundness proof (core Lean, no Mathlib;
native, Neon review pending). Graph `g : Nat → Nat → Bool` on 0…8 (symmetric, loopless, C₈-free), pinned by a pattern
(Pp edges, Pm non-edges) and a degree order `ge`, with degree sum ≥ 40 (≥ 20 edges). A passing tree shows `Res g`: either
g is "QH-closed" (every 7-path-free set has ≤ a vertices, 6a + Σdeg ≤ 92, and there is no admissible pair (S,T)) or g is
one of the listed survivors. Leaves: `sum` (Σ of degree upper bounds < 40), `deg` (order violated), `qh` (witness paths +
exhaustive free-set bound + DFS over the 4 classes S/T/ST/R), `surv`, `ext` (subtree proved in another module).
-/

@[expose] public section
namespace K4D10Z
open K4D10S.CS

/-! ### paths and witness masks -/

def consec (g : Nat → Nat → Bool) (c : List Nat) : Bool :=
  (List.range (c.length - 1)).all (fun i => g (c.getD i 0) (c.getD (i + 1) 0))

def pathOK (A k : Nat) (c : List Nat) : Bool :=
  c.length == k && nodupB c && c.all (· < 9) && consec (has A) c

/-- semantic path with k vertices -/
def PathG (g : Nat → Nat → Bool) (k : Nat) (c : List Nat) : Prop :=
  c.length = k ∧ nodupB c = true ∧ (∀ x ∈ c, x < 9) ∧ consec g c = true

/-- p and q are the two ends of a k-vertex path of g -/
def P (g : Nat → Nat → Bool) (k p q : Nat) : Prop :=
  ∃ c, PathG g k c ∧ ((c.headD 0 = p ∧ c.getLastD 0 = q) ∨ (c.headD 0 = q ∧ c.getLastD 0 = p))

theorem P_symm {g : Nat → Nat → Bool} {k p q : Nat} (h : P g k p q) : P g k q p := by
  obtain ⟨c, hc, h | h⟩ := h
  · exact ⟨c, hc, Or.inr h⟩
  · exact ⟨c, hc, Or.inl h⟩

def rel : List (List Nat) → Nat → Nat
  | [], _ => 0
  | c :: w, v => rel w v ||| (if c.headD 0 = v then 2 ^ c.getLastD 0 else 0) |||
      (if c.getLastD 0 = v then 2 ^ c.headD 0 else 0)

def masks (w : List (List Nat)) : List Nat := (List.range 9).map (rel w)

theorem testBit_ite_pow (b : Prop) [Decidable b] (e q : Nat) :
    (if b then 2 ^ e else 0).testBit q = true → b ∧ e = q := by
  intro h'
  by_cases hb : b
  · rw [if_pos hb, Nat.testBit_two_pow] at h'; exact ⟨hb, by simpa using h'⟩
  · rw [if_neg hb, Nat.zero_testBit] at h'; exact absurd h' (by decide)

theorem rel_sound (w : List (List Nat)) (v q : Nat) (h : (rel w v).testBit q = true) :
    ∃ c ∈ w, (c.headD 0 = v ∧ c.getLastD 0 = q) ∨ (c.getLastD 0 = v ∧ c.headD 0 = q) := by
  induction w with
  | nil => simp [rel] at h
  | cons c w ih =>
    simp only [rel, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨c', hc', h'⟩ := ih h; exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    · obtain ⟨h1, h2⟩ := testBit_ite_pow _ _ _ h; exact ⟨c, List.mem_cons_self .., Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨h1, h2⟩ := testBit_ite_pow _ _ _ h; exact ⟨c, List.mem_cons_self .., Or.inr ⟨h1, h2⟩⟩

/-- every bit of R[p] at q < 9 is a k-path between p and q -/
def Rsound (R : List Nat) (g : Nat → Nat → Bool) (k : Nat) : Prop :=
  ∀ p q, p < 9 → q < 9 → (R.getD p 0).testBit q = true → P g k p q

theorem consec_mono {A g : Nat → Nat → Bool} (h : ∀ x y, x < 9 → y < 9 → A x y = true → g x y = true)
    (c : List Nat) (hc : ∀ x ∈ c, x < 9) (hA : consec A c = true) : consec g c = true := by
  unfold consec at *
  rw [List.all_eq_true] at *
  intro i hi
  have hi' := List.mem_range.1 hi
  have hlt : ∀ j, j < c.length → c.getD j 0 < 9 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hc _ (List.getElem_mem _)
  exact h _ _ (hlt i (by omega)) (hlt (i + 1) (by omega)) (hA i hi)

theorem masks_sound {g : Nat → Nat → Bool} {A F k : Nat} (w : List (List Nat)) (hI : Inv g A F)
    (hw : w.all (pathOK A k) = true) : Rsound (masks w) g k := by
  intro p q hp _ hb
  have hm : (masks w).getD p 0 = rel w p := by
    unfold masks
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    rfl
  rw [hm] at hb
  obtain ⟨c, hcw, hc⟩ := rel_sound w p q hb
  have hok := (List.all_eq_true.1 hw) c hcw
  simp only [pathOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, hcon⟩ := hok
  refine ⟨c, ⟨hl, hnd, hlt, consec_mono (fun x y hx hy h => (hI x y (by omega) (by omega)).1 h) c hlt hcon⟩, ?_⟩
  rcases hc with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.2, h.1⟩

/-! ### free sets -/

def popc (S : Nat) : Nat := ((List.range 9).filter (fun i => S.testBit i)).length

def noself (R : List Nat) : Bool := (List.range 9).all (fun v => !(R.getD v 0).testBit v)

def freeB (R : List Nat) (S : Nat) : Bool :=
  (List.range 9).all (fun v => !S.testBit v || (R.getD v 0 &&& S) == 0)

def FreeS (g : Nat → Nat → Bool) (S : Nat) : Prop :=
  ∀ p q, p < 9 → q < 9 → S.testBit p = true → S.testBit q = true → p ≠ q → ¬ P g 7 p q

theorem high_false {S : Nat} (hS : S < 512) {q : Nat} (hq : 9 ≤ q) : S.testBit q = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (by
    have := Nat.pow_le_pow_right (by decide : 2 > 0) hq; simpa using this))

theorem and_eq_zero {a b : Nat} (h : ∀ q, a.testBit q = true → b.testBit q = true → False) : (a &&& b) = 0 := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit q <;> cases hb : b.testBit q <;> simp_all

theorem testBit_of_and_zero {a b q : Nat} (h : (a &&& b) = 0) (ha : a.testBit q = true) : b.testBit q = false := by
  have := congrArg (fun n => n.testBit q) h
  simp only [Nat.testBit_and, Nat.zero_testBit, ha, Bool.true_and] at this
  exact this

theorem freeB_of {g : Nat → Nat → Bool} {R : List Nat} {S : Nat} (hR : Rsound R g 7) (hn : noself R = true)
    (hS : S < 512) (hf : FreeS g S) : freeB R S = true := by
  unfold freeB; rw [List.all_eq_true]; intro v hv
  have hv9 := List.mem_range.1 hv
  cases hsv : S.testBit v with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
    apply and_eq_zero; intro q h1 h2
    have hq9 : q < 9 := by
      rcases Nat.lt_or_ge q 9 with hq | hq
      · exact hq
      · rw [high_false hS hq] at h2; exact absurd h2 (by decide)
    have hne : v ≠ q := by
      intro e; subst e
      have := (List.all_eq_true.1 hn) v hv; rw [h1] at this; exact absurd this (by decide)
    exact hf v q hv9 hq9 hsv h2 hne (hR v q hv9 hq9 h1)

def abound (R : List Nat) (a : Nat) : Bool :=
  (List.range 512).all (fun S => !freeB R S || decide (popc S ≤ a))

theorem abound_sound {g : Nat → Nat → Bool} {R : List Nat} {a : Nat} (hR : Rsound R g 7) (hn : noself R = true)
    (hb : abound R a = true) (S : Nat) (hS : S < 512) (hf : FreeS g S) : popc S ≤ a := by
  have h := (List.all_eq_true.1 hb) S (List.mem_range.2 hS)
  rw [freeB_of hR hn hS hf] at h
  simpa using h

/-! ### admissible pairs and the class DFS -/

def Cov (g : Nat → Nat → Bool) (S T : Nat) : Prop :=
  ∀ p q, p < 9 → q < 9 → g p q = true →
    S.testBit p = true ∨ T.testBit p = true ∨ S.testBit q = true ∨ T.testBit q = true

def No6 (g : Nat → Nat → Bool) (S T : Nat) : Prop :=
  ∀ p q, p < 9 → q < 9 → S.testBit p = true → T.testBit q = true → p ≠ q → ¬ P g 6 p q

def AdmS (g : Nat → Nat → Bool) (S T : Nat) : Prop :=
  S < 512 ∧ T < 512 ∧ FreeS g S ∧ FreeS g T ∧ Cov g S T ∧ No6 g S T

def indOK (A v R : Nat) : Bool := (List.range 9).all (fun w => !R.testBit w || !has A v w)

def nd (A : Nat) (R7 R6 : List Nat) (fin : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, S, T, _ => fin S T
  | k + 1, v, S, T, R =>
    (!indOK A v R || nd A R7 R6 fin k (v + 1) S T (R ||| 2 ^ v)) &&
    (!((R7.getD v 0 &&& S) == 0 && (R6.getD v 0 &&& T) == 0) || nd A R7 R6 fin k (v + 1) (S ||| 2 ^ v) T R) &&
    (!((R7.getD v 0 &&& T) == 0 && (R6.getD v 0 &&& S) == 0) || nd A R7 R6 fin k (v + 1) S (T ||| 2 ^ v) R) &&
    (!((R7.getD v 0 &&& S) == 0 && (R6.getD v 0 &&& T) == 0 && (R7.getD v 0 &&& T) == 0 &&
        (R6.getD v 0 &&& S) == 0) || nd A R7 R6 fin k (v + 1) (S ||| 2 ^ v) (T ||| 2 ^ v) R)

theorem testBit_or_pow (S v i : Nat) : (S ||| 2 ^ v).testBit i = (S.testBit i || decide (i = v)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  cases h : decide (i = v) <;> cases h' : decide (v = i) <;> simp_all

theorem bit_lt9 {S : Nat} (hS : S < 512) {i : Nat} (h : S.testBit i = true) : i < 9 := by
  rcases Nat.lt_or_ge i 9 with hi | hi
  · exact hi
  · rw [high_false hS hi] at h; exact absurd h (by decide)

theorem nd_sound (A : Nat) (R7 R6 : List Nat) (fin : Nat → Nat → Bool) (S0 T0 : Nat) (hS0 : S0 < 512) (hT0 : T0 < 512)
    (h7S : ∀ p q, p < 9 → q < 9 → S0.testBit p = true → S0.testBit q = true → (R7.getD p 0).testBit q = false)
    (h7T : ∀ p q, p < 9 → q < 9 → T0.testBit p = true → T0.testBit q = true → (R7.getD p 0).testBit q = false)
    (h6a : ∀ p q, p < 9 → q < 9 → S0.testBit p = true → T0.testBit q = true → (R6.getD p 0).testBit q = false)
    (h6b : ∀ p q, p < 9 → q < 9 → S0.testBit p = true → T0.testBit q = true → (R6.getD q 0).testBit p = false)
    (hind : ∀ p q, p < 9 → q < 9 → S0.testBit p = false → T0.testBit p = false → S0.testBit q = false →
      T0.testBit q = false → has A p q = false) :
    ∀ k v S T R, v + k = 9 →
      (∀ i, S.testBit i = true ↔ i < v ∧ S0.testBit i = true) →
      (∀ i, T.testBit i = true ↔ i < v ∧ T0.testBit i = true) →
      (∀ i, R.testBit i = true ↔ i < v ∧ S0.testBit i = false ∧ T0.testBit i = false) →
      nd A R7 R6 fin k v S T R = true → fin S0 T0 = true := by
  intro k
  induction k with
  | zero =>
    intro v S T R hv hS hT _ h
    have hv9 : v = 9 := by omega
    have e1 : S = S0 := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2
      ⟨fun h => ((hS i).1 h).2, fun h => (hS i).2 ⟨by have := bit_lt9 hS0 h; omega, h⟩⟩
    have e2 : T = T0 := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2
      ⟨fun h => ((hT i).1 h).2, fun h => (hT i).2 ⟨by have := bit_lt9 hT0 h; omega, h⟩⟩
    rw [← e1, ← e2]; exact h
  | succ k ih =>
    intro v S T R hv hS hT hR h
    have hv9 : v < 9 := by omega
    simp only [nd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hR', hSb⟩, hTb⟩, hSTb⟩ := h
    have gS7 : S0.testBit v = true → (R7.getD v 0 &&& S) = 0 := fun hv0 => and_eq_zero fun q h1 h2 => by
      obtain ⟨hq, h2⟩ := (hS q).1 h2
      rw [h7S v q hv9 (by omega) hv0 h2] at h1; exact absurd h1 (by decide)
    have gT7 : T0.testBit v = true → (R7.getD v 0 &&& T) = 0 := fun hv0 => and_eq_zero fun q h1 h2 => by
      obtain ⟨hq, h2⟩ := (hT q).1 h2
      rw [h7T v q hv9 (by omega) hv0 h2] at h1; exact absurd h1 (by decide)
    have gS6 : S0.testBit v = true → (R6.getD v 0 &&& T) = 0 := fun hv0 => and_eq_zero fun q h1 h2 => by
      obtain ⟨hq, h2⟩ := (hT q).1 h2
      rw [h6a v q hv9 (by omega) hv0 h2] at h1; exact absurd h1 (by decide)
    have gT6 : T0.testBit v = true → (R6.getD v 0 &&& S) = 0 := fun hv0 => and_eq_zero fun q h1 h2 => by
      obtain ⟨hq, h2⟩ := (hS q).1 h2
      rw [h6b q v (by omega) hv9 h2 hv0] at h1; exact absurd h1 (by decide)
    have upd : ∀ (X X0 : Nat), (∀ i, X.testBit i = true ↔ i < v ∧ X0.testBit i = true) → X0.testBit v = true →
        ∀ i, (X ||| 2 ^ v).testBit i = true ↔ i < v + 1 ∧ X0.testBit i = true := fun X X0 hX hx i => by
      rw [testBit_or_pow, Bool.or_eq_true, decide_eq_true_eq, hX i]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, hx⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge i v with h3 | h3
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr (by omega)
    have keep : ∀ (X X0 : Nat), (∀ i, X.testBit i = true ↔ i < v ∧ X0.testBit i = true) → X0.testBit v = false →
        ∀ i, X.testBit i = true ↔ i < v + 1 ∧ X0.testBit i = true := fun X X0 hX hx i => by
      rw [hX i]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge i v with h3 | h3
        · exact ⟨h3, h2⟩
        · have : i = v := by omega
          subst this; rw [hx] at h2; exact absurd h2 (by decide)
    have keepR : (S0.testBit v = true ∨ T0.testBit v = true) →
        ∀ i, R.testBit i = true ↔ i < v + 1 ∧ S0.testBit i = false ∧ T0.testBit i = false := fun hst i => by
      rw [hR i]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge i v with h4 | h4
        · exact ⟨h4, h2, h3⟩
        · have : i = v := by omega
          subst this
          rcases hst with h | h
          · rw [h] at h2; exact absurd h2 (by decide)
          · rw [h] at h3; exact absurd h3 (by decide)
    cases hs : S0.testBit v <;> cases ht : T0.testBit v
    · have hind' : indOK A v R = true := by
        unfold indOK; rw [List.all_eq_true]; intro w hw
        have hw9 := List.mem_range.1 hw
        cases hRw : R.testBit w with
        | false => rfl
        | true =>
          obtain ⟨_, h2, h3⟩ := (hR w).1 hRw
          rw [hind v w hv9 hw9 hs ht h2 h3]; rfl
      rcases hR' with h | h
      · rw [hind'] at h; exact absurd h (by decide)
      refine ih (v + 1) S T (R ||| 2 ^ v) (by omega) (keep S S0 hS hs) (keep T T0 hT ht) ?_ h
      intro i; rw [testBit_or_pow, Bool.or_eq_true, decide_eq_true_eq, hR i]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, hs, ht⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge i v with h3 | h3
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr (by omega)
    · rcases hTb with h | h
      · rw [gT7 ht, gT6 ht] at h; exact absurd h (by decide)
      exact ih (v + 1) S (T ||| 2 ^ v) R (by omega) (keep S S0 hS hs) (upd T T0 hT ht) (keepR (Or.inr ht)) h
    · rcases hSb with h | h
      · rw [gS7 hs, gS6 hs] at h; exact absurd h (by decide)
      exact ih (v + 1) (S ||| 2 ^ v) T R (by omega) (upd S S0 hS hs) (keep T T0 hT ht) (keepR (Or.inl hs)) h
    · rcases hSTb with h | h
      · rw [gS7 hs, gS6 hs, gT7 ht, gT6 ht] at h; exact absurd h (by decide)
      exact ih (v + 1) (S ||| 2 ^ v) (T ||| 2 ^ v) R (by omega) (upd S S0 hS hs) (upd T T0 hT ht)
        (keepR (Or.inl hs)) h

/-- the DFS run from the empty prefix: every admissible pair satisfies `fin` -/
theorem adm_fin {g : Nat → Nat → Bool} {A F : Nat} {R7 R6 : List Nat} {fin : Nat → Nat → Bool} (hI : Inv g A F)
    (h7 : Rsound R7 g 7) (h6 : Rsound R6 g 6) (hn7 : noself R7 = true) (hn6 : noself R6 = true)
    (hnd : nd A R7 R6 fin 9 0 0 0 0 = true) (S T : Nat) (hadm : AdmS g S T) : fin S T = true := by
  obtain ⟨hS, hT, hfS, hfT, hcov, h6S⟩ := hadm
  have ns : ∀ (R : List Nat), noself R = true → ∀ p, p < 9 → (R.getD p 0).testBit p = false := fun R hn p hp => by
    have := (List.all_eq_true.1 hn) p (List.mem_range.2 hp); simpa using this
  refine nd_sound A R7 R6 fin S T hS hT ?_ ?_ ?_ ?_ ?_ 9 0 0 0 0 rfl (fun i => by simp) (fun i => by simp) (fun i => by simp) hnd
  · intro p q hp hq h1 h2
    cases hb : (R7.getD p 0).testBit q with
    | false => rfl
    | true =>
      exfalso
      have hne : p ≠ q := fun e => by subst e; rw [ns R7 hn7 p hp] at hb; exact absurd hb (by decide)
      exact hfS p q hp hq h1 h2 hne (h7 p q hp hq hb)
  · intro p q hp hq h1 h2
    cases hb : (R7.getD p 0).testBit q with
    | false => rfl
    | true =>
      exfalso
      have hne : p ≠ q := fun e => by subst e; rw [ns R7 hn7 p hp] at hb; exact absurd hb (by decide)
      exact hfT p q hp hq h1 h2 hne (h7 p q hp hq hb)
  · intro p q hp hq h1 h2
    cases hb : (R6.getD p 0).testBit q with
    | false => rfl
    | true =>
      exfalso
      have hne : p ≠ q := fun e => by subst e; rw [ns R6 hn6 p hp] at hb; exact absurd hb (by decide)
      exact h6S p q hp hq h1 h2 hne (h6 p q hp hq hb)
  · intro p q hp hq h1 h2
    cases hb : (R6.getD q 0).testBit p with
    | false => rfl
    | true =>
      exfalso
      have hne : q ≠ p := fun e => by subst e; rw [ns R6 hn6 q hq] at hb; exact absurd hb (by decide)
      exact h6S p q hp hq h1 h2 (Ne.symm hne) (P_symm (h6 q p hq hp hb))
  · intro p q hp hq h1 h2 h3 h4
    cases hb : has A p q with
    | false => rfl
    | true =>
      exfalso
      have hg := (hI p q (by omega) (by omega)).1 hb
      rcases hcov p q hp hq hg with h | h | h | h <;> simp_all

end K4D10Z
end
