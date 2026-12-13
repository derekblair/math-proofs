import Mathlib

/-!
A linear-size comparator for fixed-width words, with a unique assignment
to the intermediate Boolean gates. This is gate-trace semantics, not yet
a conversion of these gates to the finite-slot networks of Theorem 2.2.
-/

namespace Mathproofs.MatrixExponent.WordComparator

def tail {n : ℕ} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x i.succ

def value : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + value n (tail x)

theorem value_lt_pow (n : ℕ) (x : Fin n → Bool) : value n x < 2 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h := ih (tail x)
    cases hb : x 0 <;> simp [value, hb, pow_succ] <;> omega

-- The updated carry is the majority of !a, b, inner.
def update (a b inner : Bool) : Bool :=
  ((!a) && (b || inner)) || (b && inner)

def carry (tie : Bool) : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => tie
  | n + 1, x, y => update (x 0) (y 0) (carry tie n (tail x) (tail y))

theorem carry_lt (n : ℕ) (x y : Fin n → Bool) :
    carry false n x y = decide (value n x < value n y) := by
  induction n with
  | zero => simp [carry, value]
  | succ n ih =>
    have hx := value_lt_pow n (tail x)
    have hy := value_lt_pow n (tail y)
    cases ha : x 0 <;> cases hb : y 0
    · simp [carry, ha, hb, ih, update, value]
    · have h : value (n + 1) x < value (n + 1) y := by
        simp only [value, ha, hb, Bool.false_eq_true, ite_true, ite_false]
        omega
      simp [carry, ha, hb, update, h]
    · have h : ¬ value (n + 1) x < value (n + 1) y := by
        simp only [value, ha, hb, Bool.false_eq_true, ite_true, ite_false]
        omega
      simp [carry, ha, hb, update, h]
    · simp [carry, ha, hb, ih, update, value]

theorem carry_le (n : ℕ) (x y : Fin n → Bool) :
    carry true n x y = decide (value n x ≤ value n y) := by
  induction n with
  | zero => simp [carry, value]
  | succ n ih =>
    have hx := value_lt_pow n (tail x)
    have hy := value_lt_pow n (tail y)
    cases ha : x 0 <;> cases hb : y 0
    · simp [carry, ha, hb, ih, update, value]
    · have h : value (n + 1) x ≤ value (n + 1) y := by
        simp only [value, ha, hb, Bool.false_eq_true, ite_true, ite_false]
        omega
      simp [carry, ha, hb, update, h]
    · have h : ¬ value (n + 1) x ≤ value (n + 1) y := by
        simp only [value, ha, hb, Bool.false_eq_true, ite_true, ite_false]
        omega
      simp [carry, ha, hb, update, h]
    · simp [carry, ha, hb, ih, update, value]

structure Step where
  inv : Bool
  either : Bool
  left : Bool
  right : Bool
  out : Bool

def gates (a b inner : Bool) : Step where
  inv := !a
  either := b || inner
  left := (!a) && (b || inner)
  right := b && inner
  out := update a b inner

/-- One unary NOT and four binary gates. Each equation has at most three
    slots, before implementing fan-out separately. -/
def Step.Valid (s : Step) (a b inner : Bool) : Prop :=
  s.inv = !a ∧ s.either = (b || inner) ∧ s.left = (s.inv && s.either) ∧
  s.right = (b && inner) ∧ s.out = (s.left || s.right)

theorem gates_valid (a b inner : Bool) : (gates a b inner).Valid a b inner := by
  simp [gates, Step.Valid, update]

theorem valid_step_eq (a b inner : Bool) (s : Step) (h : s.Valid a b inner) :
    s = gates a b inner := by
  rcases s with ⟨inv, either, left, right, out⟩
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
  simp only [gates, update]
  congr <;> simp_all

def trace (tie : Bool) : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → List Step
  | 0, _, _ => []
  | n+1, x, y =>
    gates (x 0) (y 0) (carry tie n (tail x) (tail y)) :: trace tie n (tail x) (tail y)

def ValidTrace (tie : Bool) :
    (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool → List Step → Prop
  | 0, _, _, o, t => o = tie ∧ t = []
  | _+1, _, _, _, [] => False
  | n+1, x, y, o, s :: t => ∃ i, s.Valid (x 0) (y 0) i ∧
      o = s.out ∧ ValidTrace tie n (tail x) (tail y) i t

theorem trace_iff (tie : Bool) (n : ℕ) (x y : Fin n → Bool) (o : Bool) (t : List Step) :
    ValidTrace tie n x y o t ↔ o = carry tie n x y ∧ t = trace tie n x y := by
  induction n generalizing o t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => simp [ValidTrace, trace]
    | cons s t =>
      constructor
      · rintro ⟨i, hs, rfl, ht⟩
        obtain ⟨rfl, rfl⟩ := (ih (tail x) (tail y) i t).mp ht
        rw [valid_step_eq _ _ _ _ hs]
        exact ⟨rfl, rfl⟩
      · rintro ⟨ho, ht⟩
        simp only [trace, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        refine ⟨_, gates_valid _ _ _, ho, ?_⟩
        exact (ih (tail x) (tail y) _ _).mpr ⟨rfl, rfl⟩

theorem trace_length (tie : Bool) (n : ℕ) (x y : Fin n → Bool) :
    (trace tie n x y).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trace, ih]

theorem accepted_iff (n : ℕ) (x y : Fin n → Bool) :
    (∃ t, ValidTrace true n x y true t) ↔ value n x ≤ value n y := by
  simp only [trace_iff, carry_le]
  constructor
  · rintro ⟨_, h, _⟩
    exact of_decide_eq_true h.symm
  · intro h
    exact ⟨trace true n x y, (decide_eq_true h).symm, rfl⟩

theorem acceptance_unique (n : ℕ) (x y : Fin n → Bool) (t₁ t₂ : List Step)
    (h₁ : ValidTrace true n x y true t₁) (h₂ : ValidTrace true n x y true t₂) :
    t₁ = t₂ := ((trace_iff _ _ _ _ _ _).mp h₁).2.trans ((trace_iff _ _ _ _ _ _).mp h₂).2.symm

def gateCount (t : List Step) : ℕ := 5 * t.length

theorem gateCount_eq (tie : Bool) (n : ℕ) (x y : Fin n → Bool) :
    gateCount (trace tie n x y) = 5 * n := by
  rw [gateCount, trace_length]

#print axioms carry_lt
#print axioms carry_le
#print axioms trace_iff
#print axioms accepted_iff
#print axioms acceptance_unique
#print axioms gateCount_eq


/-- Transparent gate trace for a two-output, one-bit controlled swap. -/
structure BitSwap where
  loL : Bool
  loR : Bool
  hiL : Bool
  hiR : Bool
  lo : Bool
  hi : Bool

def bitSwap (select inv a b : Bool) : BitSwap where
  loL := inv && a
  loR := select && b
  hiL := inv && b
  hiR := select && a
  lo := (inv && a) || (select && b)
  hi := (inv && b) || (select && a)

def BitSwap.Valid (g : BitSwap) (select inv a b : Bool) : Prop :=
  g.loL = (inv && a) ∧ g.loR = (select && b) ∧
  g.hiL = (inv && b) ∧ g.hiR = (select && a) ∧
  g.lo = (g.loL || g.loR) ∧ g.hi = (g.hiL || g.hiR)

theorem valid_bitSwap_iff (g : BitSwap) (select inv a b : Bool) :
    g.Valid select inv a b ↔ g = bitSwap select inv a b := by
  constructor
  · rcases g with ⟨l, r, l', r', o, o'⟩
    rintro ⟨hl, hr, hl', hr', ho, ho'⟩
    simp only [bitSwap]
    congr <;> simp_all
  · rintro rfl
    simp [BitSwap.Valid, bitSwap]

theorem bitSwap_lo (s a b : Bool) :
    (bitSwap s (!s) a b).lo = (if s then b else a) := by
  cases s <;> simp [bitSwap]

theorem bitSwap_hi (s a b : Bool) :
    (bitSwap s (!s) a b).hi = (if s then a else b) := by
  cases s <;> simp [bitSwap]

structure SwapTrace (n : ℕ) where
  steps : List Step
  select : Bool
  inv : Bool
  switches : Fin n → BitSwap

def swapTrace (n : ℕ) (x y : Fin n → Bool) : SwapTrace n where
  steps := trace false n y x
  select := carry false n y x
  inv := !(carry false n y x)
  switches := fun i => bitSwap (carry false n y x) (!(carry false n y x)) (x i) (y i)

def SwapTrace.Valid {n : ℕ} (s : SwapTrace n) (x y : Fin n → Bool) : Prop :=
  ValidTrace false n y x s.select s.steps ∧ s.inv = !s.select ∧
    ∀ i, (s.switches i).Valid s.select s.inv (x i) (y i)

theorem valid_swapTrace_iff {n : ℕ} (s : SwapTrace n) (x y : Fin n → Bool) :
    s.Valid x y ↔ s = swapTrace n x y := by
  constructor
  · rcases s with ⟨steps, select, inv, switches⟩
    rintro ⟨h, hinv, hswitch⟩
    obtain ⟨hsel, hs⟩ := (trace_iff false n y x select steps).mp h
    subst steps
    subst select
    change inv = !(carry false n y x) at hinv
    subst inv
    have hs' : switches = fun i => bitSwap (carry false n y x)
        (!(carry false n y x)) (x i) (y i) := by
      funext i
      exact (valid_bitSwap_iff _ _ _ _ _).mp (hswitch i)
    subst switches
    rfl
  · rintro rfl
    refine ⟨(trace_iff false n y x _ _).mpr ⟨rfl,rfl⟩, rfl, ?_⟩
    intro i
    exact (valid_bitSwap_iff _ _ _ _ _).mpr rfl

def swapOutputs {n : ℕ} (s : SwapTrace n) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun i => (s.switches i).lo, fun i => (s.switches i).hi)

theorem swapOutputs_spec (n : ℕ) (x y : Fin n → Bool) :
    swapOutputs (swapTrace n x y) = (if value n y < value n x then (y,x) else (x,y)) := by
  by_cases h : value n y < value n x
  · apply Prod.ext
    · funext i
      simp [swapOutputs, swapTrace, bitSwap, carry_lt, h]
    · funext i
      simp [swapOutputs, swapTrace, bitSwap, carry_lt, h]
  · apply Prod.ext
    · funext i
      simp [swapOutputs, swapTrace, bitSwap, carry_lt, h]
    · funext i
      simp [swapOutputs, swapTrace, bitSwap, carry_lt, h]

theorem swapOutputs_values (n : ℕ) (x y : Fin n → Bool) :
    (value n (swapOutputs (swapTrace n x y)).1,
     value n (swapOutputs (swapTrace n x y)).2) =
      (min (value n x) (value n y), max (value n x) (value n y)) := by
  rw [swapOutputs_spec]
  by_cases h : value n y < value n x
  · simp [h, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
  · have h' : value n x ≤ value n y := Nat.le_of_not_gt h
    simp [h, min_eq_left h', max_eq_right h']

/-- Two products and an OR for each of two outputs, plus one shared NOT. -/
def swapGateCount {n : ℕ} (s : SwapTrace n) : ℕ :=
  gateCount s.steps + 6 * Fintype.card (Fin n) + 1

theorem swapGateCount_exact (n : ℕ) (x y : Fin n → Bool) :
    swapGateCount (swapTrace n x y) = 11 * n + 1 := by
  unfold swapGateCount
  change gateCount (trace false n y x) + 6 * Fintype.card (Fin n) + 1 = _
  rw [gateCount_eq, Fintype.card_fin]
  omega

#print axioms valid_swapTrace_iff
#print axioms swapOutputs_values
#print axioms swapGateCount_exact

end Mathproofs.MatrixExponent.WordComparator

