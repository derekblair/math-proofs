module

/-
K4D10S.ChordSound — binary certificate trees for Lemma CH(n) with a SOUNDNESS PROOF (core Lean, no Mathlib).
Graph: any `g : Nat → Nat → Bool`, symmetric, loopless; vertices are 0…n−1 (n ≤ 16).
`C8free n g`: no list of 8 distinct vertices < n with every cyclic consecutive pair adjacent.
Theorem `chk_sound`: if `chk n t (cyc L) 0 = true`, then no such g with min degree ≥ 4 (on 0…n−1) and C8free contains
the cycle 0,1,…,L−1. native, Neon review pending.
-/

@[expose] public section

namespace K4D10S.CS

def has (A a b : Nat) : Bool := A.testBit (16 * a + b)
def add (A a b : Nat) : Nat := A ||| 2 ^ (16 * a + b) ||| 2 ^ (16 * b + a)

def nodupB : List Nat → Bool
  | [] => true
  | x :: t => !t.contains x && nodupB t

def deg (n A v : Nat) : Nat := ((List.range n).filter (fun w => has A v w)).length
def allowed (n A F v : Nat) : List Nat :=
  (List.range n).filter (fun w => w != v && !has A v w && !has F v w)

def witOK (n A : Nat) (c : List Nat) : Bool :=
  c.length == 8 && nodupB c && c.all (· < n) &&
  (List.range 7).all (fun i => has A (c.getD (i+1) 0) (c.getD ((i+2) % 8) 0))

inductive T
  | forb (c : List Nat) (t : T)
  | deg (v : Nat)
  | split (v w : Nat) (t1 t2 : T)

def chk (n : Nat) : T → Nat → Nat → Bool
  | .forb c t, A, F => witOK n A c && chk n t A (add F (c.getD 0 0) (c.getD 1 0))
  | .deg v, A, F => decide (v < n) && decide (deg n A v + (allowed n A F v).length < 4)
  | .split v w t1 t2, A, F => decide (v < n) && decide (w < n) && chk n t1 (add A v w) F && chk n t2 A (add F v w)

def cycAux (L : Nat) : List Nat → Nat → Nat
  | [], A => A
  | i :: is, A => cycAux L is (add A i ((i + 1) % L))
def cyc (L : Nat) : Nat := cycAux L (List.range L) 0

def C8free (n : Nat) (g : Nat → Nat → Bool) : Prop :=
  ∀ c : List Nat, c.length = 8 → nodupB c = true → (∀ x ∈ c, x < n) →
    (∀ i, i < 8 → g (c.getD i 0) (c.getD ((i + 1) % 8) 0) = true) → False

def Inv (g : Nat → Nat → Bool) (A F : Nat) : Prop :=
  ∀ x y, x < 16 → y < 16 → (has A x y = true → g x y = true) ∧ (has F x y = true → g x y = false)

theorem has_add {A a b x y : Nat} (ha : a < 16) (hb : b < 16) (hx : x < 16) (hy : y < 16) :
    has (add A a b) x y = true ↔ has A x y = true ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [has, add, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

theorem has_zero (x y : Nat) : has 0 x y = false := by simp [has]

theorem len_filter_le_add (l : List Nat) (p q r : Nat → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
      simp_all [List.filter_cons] <;> omega

theorem getD_lt {c : List Nat} {n : Nat} (hc : ∀ x ∈ c, x < n) (hn : 0 < n) (i : Nat) : c.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : c[i]? with
  | none => simpa using hn
  | some v => simpa using hc v (List.mem_of_getElem? h)

theorem chk_sound (n : Nat) (hn : n ≤ 16) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hloop : ∀ a, g a a = false) (hdeg : ∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length)
    (hfree : C8free n g) : ∀ (t : T) (A F : Nat), Inv g A F → chk n t A F = true → False := by
  intro t
  induction t with
  | forb c t ih =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hw, ht⟩ := h
    simp only [witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hw
    obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, hpath⟩ := hw
    have hn0 : 0 < n := by
      have : c ≠ [] := by intro e; simp [e] at hl
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c this
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt x hx)
    have hv : ∀ i, c.getD i 0 < 16 := fun i => Nat.lt_of_lt_of_le (getD_lt hlt hn0 i) hn
    -- the forbidden pair is a non-edge
    have hne : g (c.getD 0 0) (c.getD 1 0) = false := by
      cases hg : g (c.getD 0 0) (c.getD 1 0) with
      | false => rfl
      | true =>
        exfalso
        refine hfree c hl hnd hlt ?_
        intro i hi
        match i, hi with
        | 0, _ => simpa using hg
        | k + 1, hk =>
          have := hpath k (by omega)
          exact (hI _ _ (hv _) (hv _)).1 this
    refine ih A _ ?_ ht
    intro x y hx hy
    refine ⟨(hI x y hx hy).1, ?_⟩
    intro hF
    rcases (has_add (hv 0) (hv 1) hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hI x y hx hy).2 h
    · exact hne
    · rw [hsym]; exact hne
  | deg v =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hvn, hlt⟩ := h
    have hcount := len_filter_le_add (List.range n) (g v) (fun w => has A v w)
      (fun w => w != v && !has A v w && !has F v w) (by
        intro w hw hg
        have hwn : w < 16 := Nat.lt_of_lt_of_le (List.mem_range.1 hw) hn
        have hv16 : v < 16 := Nat.lt_of_lt_of_le hvn hn
        cases hA : has A v w with
        | true => exact Or.inl rfl
        | false =>
          right
          have hF : has F v w = false := by
            cases hF' : has F v w with
            | false => rfl
            | true => have := (hI v w hv16 hwn).2 hF'; rw [this] at hg; exact absurd hg (by decide)
          have hwv : (w != v) = true := by
            cases e : (w != v) with
            | true => rfl
            | false =>
              have : w = v := by simpa using e
              subst this; rw [hloop] at hg; exact absurd hg (by decide)
          simp [hwv, hF])
    have := hdeg v hvn
    unfold deg allowed at hlt
    omega
  | split v w t1 t2 ih1 ih2 =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hvn, hwn⟩, h1⟩, h2⟩ := h
    have hv16 : v < 16 := Nat.lt_of_lt_of_le hvn hn
    have hw16 : w < 16 := Nat.lt_of_lt_of_le hwn hn
    cases hg : g v w with
    | true =>
      refine ih1 _ F ?_ h1
      intro x y hx hy
      refine ⟨?_, (hI x y hx hy).2⟩
      intro hA
      rcases (has_add hv16 hw16 hx hy).1 hA with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hI x y hx hy).1 h
      · exact hg
      · rw [hsym]; exact hg
    | false =>
      refine ih2 A _ ?_ h2
      intro x y hx hy
      refine ⟨(hI x y hx hy).1, ?_⟩
      intro hF
      rcases (has_add hv16 hw16 hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hI x y hx hy).2 h
      · exact hg
      · rw [hsym]; exact hg

theorem cycAux_inv (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (L : Nat) (hL : L ≤ 16)
    (hc : ∀ i, i < L → g i ((i + 1) % L) = true) :
    ∀ (l : List Nat) (A : Nat), (∀ i ∈ l, i < L) → Inv g A 0 → Inv g (cycAux L l A) 0 := by
  intro l
  induction l with
  | nil => intro A _ h; exact h
  | cons i is ih =>
    intro A hl hI
    simp only [cycAux]
    apply ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi : i < L := hl i (List.mem_cons_self ..)
    have hi16 : i < 16 := by omega
    have hj16 : (i + 1) % L < 16 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hL
    intro x y hx hy
    refine ⟨?_, fun h => by simp [has_zero] at h⟩
    intro hA
    rcases (has_add hi16 hj16 hx hy).1 hA with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hI x y hx hy).1 h
    · exact hc _ hi
    · rw [hsym]; exact hc _ hi

/-- Lemma CH, certificate form: a passing certificate excludes every C8-free, min-degree-≥4 graph on 0…n−1
that contains the cycle 0,1,…,L−1. -/
theorem ch_of_chk (n L : Nat) (hn : n ≤ 16) (hL : L ≤ n) (t : T) (hchk : chk n t (cyc L) 0 = true)
    (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hloop : ∀ a, g a a = false)
    (hdeg : ∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length) (hfree : C8free n g)
    (hc : ∀ i, i < L → g i ((i + 1) % L) = true) : False := by
  refine chk_sound n hn g hsym hloop hdeg hfree t (cyc L) 0 ?_ hchk
  apply cycAux_inv g hsym L (by omega) hc _ 0 (fun i hi => List.mem_range.1 hi)
  intro x y _ _
  simp [has_zero]

/-- composition lemmas, so one certificate can be split across modules -/
theorem split_comb (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) {A F v w : Nat} (hv : v < 16) (hw : w < 16)
    (h1 : Inv g (add A v w) F → False) (h2 : Inv g A (add F v w) → False) (hI : Inv g A F) : False := by
  cases hg : g v w with
  | true =>
    refine h1 ?_
    intro x y hx hy
    refine ⟨?_, (hI x y hx hy).2⟩
    intro hA
    rcases (has_add hv hw hx hy).1 hA with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hI x y hx hy).1 h
    · exact hg
    · rw [hsym]; exact hg
  | false =>
    refine h2 ?_
    intro x y hx hy
    refine ⟨(hI x y hx hy).1, ?_⟩
    intro hF
    rcases (has_add hv hw hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hI x y hx hy).2 h
    · exact hg
    · rw [hsym]; exact hg

theorem forb_comb (n : Nat) (hn : n ≤ 16) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hloop : ∀ a, g a a = false) (hdeg : ∀ v, v < n → 4 ≤ ((List.range n).filter (g v)).length)
    (hfree : C8free n g) {A F : Nat} (c : List Nat) (hw : witOK n A c = true)
    (h : Inv g A (add F (c.getD 0 0) (c.getD 1 0)) → False) (hI : Inv g A F) : False := by
  -- reuse chk_sound on the one-step tree `forb c t` with t replaced by the hypothesis: re-prove directly
  simp only [witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hw
  obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, hpath⟩ := hw
  have hn0 : 0 < n := by
    have : c ≠ [] := by intro e; simp [e] at hl
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c this
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt x hx)
  have hv : ∀ i, c.getD i 0 < 16 := fun i => Nat.lt_of_lt_of_le (getD_lt hlt hn0 i) hn
  have hne : g (c.getD 0 0) (c.getD 1 0) = false := by
    cases hg : g (c.getD 0 0) (c.getD 1 0) with
    | false => rfl
    | true =>
      exfalso
      refine hfree c hl hnd hlt ?_
      intro i hi
      match i, hi with
      | 0, _ => simpa using hg
      | k + 1, hk =>
        have := hpath k (by omega)
        exact (hI _ _ (hv _) (hv _)).1 this
  refine h ?_
  intro x y hx hy
  refine ⟨(hI x y hx hy).1, ?_⟩
  intro hF
  rcases (has_add (hv 0) (hv 1) hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hI x y hx hy).2 h
  · exact hne
  · rw [hsym]; exact hne

theorem cyc_inv (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (L : Nat) (hL : L ≤ 16)
    (hc : ∀ i, i < L → g i ((i + 1) % L) = true) : Inv g (cyc L) 0 := by
  apply cycAux_inv g hsym L hL hc _ 0 (fun i hi => List.mem_range.1 hi)
  intro x y _ _
  simp [has_zero]

end K4D10S.CS

end
