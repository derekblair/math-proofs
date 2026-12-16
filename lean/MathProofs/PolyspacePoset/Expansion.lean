import MathProofs.PolyspacePoset.Gate
import Mathlib.Tactic.LinearCombination

/-! Signed expansion on a fixed open simplex. Terms keep a list of
endpoint occurrences, so a square is two occurrences and a missing
endpoint can be assigned its default coordinate. -/

namespace PolyspacePoset.Volume

variable {α : Type*}

/-- A residual unit, specified by endpoint names. The Boolean says
whether the strict upper/lower comparison succeeded on this simplex. -/
inductive UnitBounds (α : Type*) where
  | single (a b : α)
  | pair (a b c d : α) (gate : Bool)

abbrev Term (α : Type*) := ℤ × List α

def choices : UnitBounds α → List (Term α)
  | .single a b => [(2,[b]),(-2,[a])]
  | .pair a b c d gate =>
    [(2,[b,d]),(-2,[a,d]),(2,[a,c]),(if gate then 0 else -2,[b,c]),
      (if gate then -1 else 0,[b,b]),(if gate then -1 else 0,[c,c])]

def area (f : α → ℚ) : UnitBounds α → ℚ
  | .single a b => f b - f a
  | .pair a b c d gate =>
    (f b - f a)*(f d - f c) - if gate then (f b - f c)^2/2 else 0

def monomial (f : α → ℚ) (t : Term α) : ℚ := t.1 * (t.2.map f).prod

theorem choices_value (f : α → ℚ) (u : UnitBounds α) :
    ((choices u).map (monomial f)).sum = 2*area f u := by
  cases u with
  | single => simp [choices,monomial,area]; ring
  | pair a b c d g => cases g <;> simp [choices,monomial,area] <;> ring

def combineTerm (t v : Term α) : Term α := (t.1*v.1,t.2 ++ v.2)

theorem monomial_mul (f : α → ℚ) (t v : Term α) :
    monomial f (combineTerm t v) = monomial f t * monomial f v := by
  simp [monomial,combineTerm]
  ring

/-- A depth-first fold. It retains only the partial monomial, not the
exponential list of terms. -/
def expand {δ : Type*} [AddCommMonoid δ] (emit : Term α → δ) :
    List (UnitBounds α) → Term α → δ
  | [], t => emit t
  | u :: us, t => ((choices u).map (fun v => expand emit us (combineTerm t v))).sum

theorem expand_value (f : α → ℚ) (us : List (UnitBounds α)) (t : Term α) :
    expand (monomial f) us t =
      monomial f t * 2^us.length * (us.map (area f)).prod := by
  induction us generalizing t with
  | nil => simp [expand]
  | cons u us ih =>
    have aux (vs : List (Term α)) :
        (vs.map (fun v => expand (monomial f) us (combineTerm t v))).sum =
        (vs.map (monomial f)).sum * (monomial f t * 2^us.length * (us.map (area f)).prod) := by
      induction vs with
      | nil => simp
      | cons v vs hv =>
        rw [List.map_cons,List.sum_cons,ih,monomial_mul,hv,List.map_cons,List.sum_cons]
        ring
    rw [expand,aux,choices_value,List.length_cons,pow_succ,List.map_cons,List.prod_cons]
    ring

theorem expansion_count (us : List (UnitBounds α)) (t : Term α) :
    expand (fun _ => (1 : ℕ)) us t = (us.map fun u => (choices u).length).prod := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih =>
    cases u <;> simp [expand,choices,ih] <;> ring

/-- A denominator in [1,n] divides the common scale n!. -/
theorem scaled_factor {d n : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    ((n.factorial / d : ℕ) : ℚ) = (n.factorial : ℚ) * (d : ℚ)⁻¹ := by
  rw [← div_eq_mul_inv,eq_div_iff (by positivity : (d : ℚ) ≠ 0),← Nat.cast_mul,
    Nat.div_mul_cancel (Nat.dvd_factorial hd hn)]

def scaledPath (n : ℕ) (ds : List ℕ) : ℕ := (ds.map fun d => n.factorial / d).prod

theorem scaled_path {n : ℕ} (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d ∧ d ≤ n) :
    (scaledPath n ds : ℚ) = (n.factorial : ℚ)^ds.length *
      (ds.map fun d : ℕ => (d : ℚ)⁻¹).prod := by
  induction ds with
  | nil => simp [scaledPath]
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have he : scaledPath n (d :: ds) = (n.factorial / d) * scaledPath n ds := rfl
    rw [he,Nat.cast_mul,scaled_factor hd.1 hd.2,ih (fun e he => h e (List.mem_cons_of_mem _ he)),
      List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

/-- One path per surviving signed summand, with multiplicity. -/
def numerator (n : ℕ) (paths : List (ℤ × List ℕ)) : ℤ :=
  (paths.map fun p => p.1 * (scaledPath n p.2 : ℤ)).sum

def pathSum (paths : List (ℤ × List ℕ)) : ℚ :=
  (paths.map fun p => (p.1 : ℚ) * (p.2.map fun d : ℕ => (d : ℚ)⁻¹).prod).sum

def Legal (n h : ℕ) (paths : List (ℤ × List ℕ)) : Prop :=
  ∀ p ∈ paths, p.2.length = h ∧ ∀ d ∈ p.2, 0 < d ∧ d ≤ n

theorem numerator_value {n h : ℕ} {paths : List (ℤ × List ℕ)} (ok : Legal n h paths) :
    (numerator n paths : ℚ) = (n.factorial : ℚ)^h * pathSum paths := by
  induction paths with
  | nil => simp [numerator,pathSum]
  | cons p ps ih =>
    obtain ⟨len,bounds⟩ := ok p List.mem_cons_self
    have a : numerator n (p :: ps) = p.1 * (scaledPath n p.2 : ℤ) + numerator n ps :=
      List.sum_cons
    have b : pathSum (p :: ps) =
        (p.1 : ℚ) * (p.2.map fun d : ℕ => (d : ℚ)⁻¹).prod + pathSum ps := List.sum_cons
    rw [a,b,Int.cast_add,Int.cast_mul,Int.cast_natCast,scaled_path p.2 bounds,len,
      ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))]
    ring

/-- Exact signed division given the volume identity for a path family.
The volume identity itself is a separate obligation. -/
theorem recover {n h units count : ℕ} {paths : List (ℤ × List ℕ)}
    (ok : Legal n h paths)
    (vol : (n.factorial : ℚ) * pathSum paths = 2^units * (count : ℚ)) :
    ((n.factorial : ℤ) * numerator n paths) /
      (2^units * (n.factorial : ℤ)^h) = (count : ℤ) := by
  have eq : (n.factorial : ℤ) * numerator n paths =
      (count : ℤ) * (2^units * (n.factorial : ℤ)^h) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [numerator_value ok]
    linear_combination (n.factorial : ℚ)^h * vol
  rw [eq,Int.mul_ediv_cancel]
  have := Nat.factorial_pos n
  positivity

end PolyspacePoset.Volume
