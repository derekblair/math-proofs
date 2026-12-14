import Mathproofs.Combinatorics.TernaryContingency

namespace TernaryMultinomial
open TernaryCover TernaryContingency

def hasProfile (a b c : Nat) (w : Word) : Bool :=
  decide (tally .a w=a ∧ tally .b w=b ∧ tally .c w=c)

def exactCount (n a b c : Nat) : Nat := count (hasProfile a b c) (words n)

def base (a b c : Nat) : Nat := if a=0 ∧ b=0 ∧ c=0 then 1 else 0

def next (previous : Nat → Nat → Nat → Nat) (a b c : Nat) : Nat :=
  (if a=0 then 0 else previous (a-1) b c) +
  (if b=0 then 0 else previous a (b-1) c) +
  (if c=0 then 0 else previous a b (c-1))

theorem profile_cons_a (a b c : Nat) (w : Word) :
    hasProfile a b c (Digit.a::w) =
      if a=0 then false else hasProfile (a-1) b c w := by
  cases a with
  | zero => simp [hasProfile,tally,count,bit,Nat.add_comm]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [hasProfile,decide_eq_true_eq]
    simp [tally,count,bit,Nat.add_comm] <;> omega

theorem profile_cons_b (a b c : Nat) (w : Word) :
    hasProfile a b c (Digit.b::w) =
      if b=0 then false else hasProfile a (b-1) c w := by
  cases b with
  | zero => simp [hasProfile,tally,count,bit,Nat.add_comm]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [hasProfile,decide_eq_true_eq]
    simp [tally,count,bit,Nat.add_comm] <;> omega

theorem profile_cons_c (a b c : Nat) (w : Word) :
    hasProfile a b c (Digit.c::w) =
      if c=0 then false else hasProfile a b (c-1) w := by
  cases c with
  | zero => simp [hasProfile,tally,count,bit,Nat.add_comm]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [hasProfile,decide_eq_true_eq]
    simp [tally,count,bit,Nat.add_comm] <;> omega

theorem exact_zero (a b c : Nat) : exactCount 0 a b c = base a b c := by
  by_cases h : a=0 ∧ b=0 ∧ c=0
  · obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  · simp [exactCount,words,count,hasProfile,tally,bit,base,h,eq_comm]

theorem exact_succ (n a b c : Nat) :
    exactCount (n+1) a b c = next (exactCount n) a b c := by
  unfold exactCount next
  rw [count_words_succ]
  simp only [sum3,profile_cons_a,profile_cons_b,profile_cons_c]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;>
    simp [ha,hb,hc,count_false]

/-- Direct recurrence, with zero guards so no spurious decrement is
ever contributed by underflow. Use as a specification for a stored table. -/
def compute : Nat → Nat → Nat → Nat → Nat
  | 0 => base
  | n+1 => next (compute n)

theorem compute_correct (n : Nat) : compute n = exactCount n := by
  induction n with
  | zero =>
    funext a b c
    exact (exact_zero a b c).symm
  | succ n ih =>
    funext a b c
    change next (compute n) a b c = exactCount (n+1) a b c
    rw [ih,exact_succ]

theorem next_congr_bounded
    (F G : Nat → Nat → Nat → Nat) (B a b c : Nat) (habc : a+b+c ≤ B)
    (h : ∀ x y z, x+y+z ≤ B → F x y z = G x y z) :
    next F a b c = next G a b c := by
  unfold next
  have ha := h (a-1) b c (by omega)
  have hb := h a (b-1) c (by omega)
  have hc := h a b (c-1) (by omega)
  rw [ha,hb,hc]

/-- Generic verifier of finite bottom-up tables on a downward-closed
simplex of color counts and a bounded range of word lengths. -/
theorem bounded_table_correct
    (T : Nat → Nat → Nat → Nat → Nat) (N B : Nat)
    (hzero : ∀ a b c, a+b+c≤B → T 0 a b c = base a b c)
    (hstep : ∀ n < N, ∀ a b c, a+b+c≤B →
      T (n+1) a b c = next (T n) a b c) :
    ∀ n ≤ N, ∀ a b c, a+b+c≤B → T n a b c = exactCount n a b c := by
  intro n
  induction n with
  | zero =>
    intro hn a b c h
    rw [hzero a b c h,exact_zero]
  | succ n ih =>
    intro hn a b c h
    rw [hstep n (by omega) a b c h,exact_succ]
    exact next_congr_bounded _ _ _ _ _ _ h (ih (by omega))

theorem bounded_table_unique
    (T U : Nat → Nat → Nat → Nat → Nat) (N B : Nat)
    (hT₀ : ∀ a b c, a+b+c≤B → T 0 a b c = base a b c)
    (hU₀ : ∀ a b c, a+b+c≤B → U 0 a b c = base a b c)
    (hTₛ : ∀ n<N, ∀ a b c, a+b+c≤B → T (n+1) a b c = next (T n) a b c)
    (hUₛ : ∀ n<N, ∀ a b c, a+b+c≤B → U (n+1) a b c = next (U n) a b c) :
    ∀ n≤N, ∀ a b c, a+b+c≤B → T n a b c = U n a b c := by
  intro n hn a b c h
  exact (bounded_table_correct T N B hT₀ hTₛ n hn a b c h).trans
    (bounded_table_correct U N B hU₀ hUₛ n hn a b c h).symm

#print axioms exact_succ
#print axioms compute_correct
#print axioms bounded_table_correct
#print axioms bounded_table_unique

def checkSimplex (B : Nat) (p : Nat → Nat → Nat → Bool) : Bool :=
  (List.range (B+1)).all fun a =>
    (List.range (B-a+1)).all fun b =>
      (List.range (B-a-b+1)).all fun c => p a b c

theorem checkSimplex_sound (B : Nat) (p : Nat → Nat → Nat → Bool)
    (h : checkSimplex B p = true) (a b c : Nat) (hh : a+b+c≤B) :
    p a b c = true := by
  unfold checkSimplex at h
  have ha : a ∈ List.range (B+1) := List.mem_range.mpr (by omega)
  have hb : b ∈ List.range (B-a+1) := List.mem_range.mpr (by omega)
  have hc : c ∈ List.range (B-a-b+1) := List.mem_range.mpr (by omega)
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb) _ hc

def checkTable (T : Nat → Nat → Nat → Nat → Nat) (N B : Nat) : Bool :=
  checkSimplex B (fun a b c => decide (T 0 a b c = base a b c)) &&
    (List.range N).all fun n =>
      checkSimplex B (fun a b c => decide (T (n+1) a b c = next (T n) a b c))

theorem checkTable_sound (T : Nat → Nat → Nat → Nat → Nat) (N B : Nat)
    (h : checkTable T N B = true) :
    ∀ n≤N, ∀ a b c, a+b+c≤B → T n a b c = exactCount n a b c := by
  have h' := (Bool.and_eq_true _ _).mp h
  apply bounded_table_correct
  · intro a b c hh
    exact of_decide_eq_true (checkSimplex_sound _ _ h'.1 a b c hh)
  · intro n hn a b c hh
    have hrow := List.all_eq_true.mp h'.2 n (List.mem_range.mpr hn)
    exact of_decide_eq_true (checkSimplex_sound _ _ hrow a b c hh)

#print axioms checkTable_sound

end TernaryMultinomial

namespace TernaryMultinomial

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_succ (n : Nat) : fact (n+1) = (n+1)*fact n := rfl

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fact_succ]; exact Nat.mul_pos (Nat.succ_pos n) ih

def denominator (a b c : Nat) : Nat := fact a * fact b * fact c

theorem denominator_pos (a b c : Nat) : 0 < denominator a b c :=
  Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)

/-- Exact count-times-factorials identity, so no division side condition
is hidden in the inductive computation. -/
theorem exact_times_denominator (n a b c : Nat) (h : a+b+c=n) :
    exactCount n a b c * denominator a b c = fact n := by
  induction n generalizing a b c with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    subst a; subst b; subst c
    rfl
  | succ n ih =>
    have ha : (if a=0 then 0 else exactCount n (a-1) b c) * denominator a b c =
        a * fact n := by
      cases a with
      | zero => simp
      | succ a =>
        have hx := ih a b c (by omega)
        rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
        unfold denominator at hx ⊢
        rw [fact_succ]
        calc
          _ = (a+1) * (exactCount n a b c * (fact a * fact b * fact c)) := by ac_rfl
          _ = _ := by rw [hx]
    have hb : (if b=0 then 0 else exactCount n a (b-1) c) * denominator a b c =
        b * fact n := by
      cases b with
      | zero => simp
      | succ b =>
        have hx := ih a b c (by omega)
        rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
        unfold denominator at hx ⊢
        rw [fact_succ]
        calc
          _ = (b+1) * (exactCount n a b c * (fact a * fact b * fact c)) := by ac_rfl
          _ = _ := by rw [hx]
    have hc : (if c=0 then 0 else exactCount n a b (c-1)) * denominator a b c =
        c * fact n := by
      cases c with
      | zero => simp
      | succ c =>
        have hx := ih a b c (by omega)
        rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one]
        unfold denominator at hx ⊢
        rw [fact_succ]
        calc
          _ = (c+1) * (exactCount n a b c * (fact a * fact b * fact c)) := by ac_rfl
          _ = _ := by rw [hx]
    rw [exact_succ,next,Nat.add_mul,Nat.add_mul,ha,hb,hc,← Nat.add_mul,← Nat.add_mul,h,fact_succ]

theorem exact_closed_quotient (n a b c : Nat) (h : a+b+c=n) :
    exactCount n a b c = fact n / denominator a b c := by
  calc
    _ = exactCount n a b c * denominator a b c / denominator a b c :=
      (Nat.mul_div_cancel _ (denominator_pos _ _ _)).symm
    _ = _ := by rw [exact_times_denominator _ _ _ _ h]

theorem exact_off_plane (n a b c : Nat) (h : a+b+c≠n) : exactCount n a b c = 0 := by
  induction n generalizing a b c with
  | zero =>
    rw [exact_zero,base]
    apply ite_eq_right
    rintro ⟨rfl,rfl,rfl⟩
    exact h rfl
  | succ n ih =>
    rw [exact_succ,next]
    have h₁ : (if a=0 then 0 else exactCount n (a-1) b c) = 0 := by
      split
      · rfl
      · exact ih _ _ _ (by omega)
    have h₂ : (if b=0 then 0 else exactCount n a (b-1) c) = 0 := by
      split
      · rfl
      · exact ih _ _ _ (by omega)
    have h₃ : (if c=0 then 0 else exactCount n a b (c-1)) = 0 := by
      split
      · rfl
      · exact ih _ _ _ (by omega)
    simp [h₁,h₂,h₃]

def multinomial (n a b c : Nat) : Nat :=
  if a+b+c=n then fact n / denominator a b c else 0

theorem exact_multinomial (n a b c : Nat) :
    exactCount n a b c = multinomial n a b c := by
  by_cases h : a+b+c=n
  · rw [multinomial,ite_eq_left h,exact_closed_quotient _ _ _ _ h]
  · rw [multinomial,ite_eq_right h,exact_off_plane _ _ _ _ h]

#print axioms exact_times_denominator
#print axioms exact_closed_quotient
#print axioms exact_off_plane
#print axioms exact_multinomial
end TernaryMultinomial
