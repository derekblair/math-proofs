import Lean
namespace AllSplitRank

theorem radix_zero (a K b : Int) (hK : 0 < K) (ha : -K < a ∧ a < K)
    (h : a + K*b = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    omega
  · have hcases : 1 ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hp | hn
    · have hh := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hK)
      simp at hh
      omega
    · have hh := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hK)
      simp at hh
      omega

def signedBinary : List Int → Int
  | [] => 0
  | d::ds => d+2*signedBinary ds

theorem signed_binary_zero (ds : List Int)
    (hd : ∀ d ∈ ds, -1 ≤ d ∧ d ≤ 1) (h : signedBinary ds = 0) :
    ∀ d ∈ ds, d = 0 := by
  induction ds with
  | nil => simp
  | cons a as ih =>
    have ha := hd a (by simp)
    have hz := radix_zero a 2 (signedBinary as) (by decide)
      (by omega) (by simpa [signedBinary] using h)
    intro d hm
    rcases List.mem_cons.mp hm with rfl | ht
    · exact hz.1
    · exact ih (fun x hx => hd x (by simp [hx])) hz.2 d ht

def thresh (x t : Int) : Int := if t ≤ x then 1 else 0

theorem exact_threshold (x : Int) :
    thresh x 0 - thresh x 1 = if x = 0 then 1 else 0 := by
  unfold thresh
  split <;> split <;> split <;> omega

theorem sign_step_pos (s d : Int) (hs : 0 < s) (hd : -1 ≤ d) :
    0 < 2*s+d := by omega
theorem sign_step_neg (s d : Int) (hs : s < 0) (hd : d ≤ 1) :
    2*s+d < 0 := by omega
theorem default_sign (s : Int) : (0 < 1+2*s) ↔ 0 ≤ s := by omega

def sep {X Y R : Type} [OfNat R 0] [Add R] [Mul R]
    (terms : List ((X → R) × (Y → R))) (x : X) (y : Y) : R :=
  terms.foldr (fun z acc => z.1 x * z.2 y + acc) 0

def restrictTerms {U V X Y R : Type} (a : U → X) (b : V → Y)
    (ts : List ((X → R) × (Y → R))) : List ((U → R) × (V → R)) :=
  ts.map (fun z => (z.1 ∘ a,z.2 ∘ b))

theorem restrict_separable {U V X Y R : Type} [OfNat R 0] [Add R] [Mul R]
    (a : U → X) (b : V → Y) (ts : List ((X → R) × (Y → R))) (u : U) (v : V) :
    sep (restrictTerms a b ts) u v = sep ts (a u) (b v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [sep,restrictTerms,Function.comp_def] at *; rw [ih]

theorem restrict_length {U V X Y R : Type} (a : U → X) (b : V → Y)
    (ts : List ((X → R) × (Y → R))) : (restrictTerms a b ts).length = ts.length := by
  simp [restrictTerms]

#print axioms radix_zero
#print axioms signed_binary_zero
#print axioms exact_threshold
#print axioms sign_step_pos
#print axioms sign_step_neg
#print axioms default_sign
#print axioms restrict_separable
#print axioms restrict_length

theorem nested_radix_zero (d flag s t K P Q : Int)
    (hk : 0 < K) (hp : 0 < P) (hq : 0 < Q)
    (hd : -K < d ∧ d < K) (hf : -P < flag ∧ flag < P)
    (hs : -Q < s ∧ s < Q)
    (h : d + K*(flag + P*(s + Q*t)) = 0) :
    d=0 ∧ flag=0 ∧ s=0 ∧ t=0 := by
  have a := radix_zero d K (flag + P*(s + Q*t)) hk hd h
  have b := radix_zero flag P (s + Q*t) hp hf a.2
  have c := radix_zero s Q t hq hs b.2
  exact ⟨a.1,b.1,c.1,c.2⟩

def highestNonzero : List Int → Int
  | [] => 0
  | d::ds => if highestNonzero ds = 0 then d else highestNonzero ds

theorem highest_code_sign (ds : List Int)
    (hd : ∀ d ∈ ds, -1 ≤ d ∧ d ≤ 1) :
    ((signedBinary ds < 0) ↔ (highestNonzero ds < 0)) ∧
    ((0 < signedBinary ds) ↔ (0 < highestNonzero ds)) ∧
    ((signedBinary ds = 0) ↔ (highestNonzero ds = 0)) := by
  induction ds with
  | nil => simp [signedBinary,highestNonzero]
  | cons d ds ih =>
    have h := ih (fun x hx => hd x (by simp [hx]))
    have hbound := hd d (by simp)
    by_cases hz : highestNonzero ds = 0
    · have hz' := h.2.2.mpr hz
      simp [signedBinary,highestNonzero,hz,hz']
    · rw [highestNonzero,if_neg hz,signedBinary]
      by_cases hp : 0 < highestNonzero ds
      · have hpos := h.2.1.mpr hp
        have hp' := sign_step_pos (signedBinary ds) d hpos hbound.1
        omega
      · have hn : highestNonzero ds < 0 := by omega
        have hneg := h.1.mpr hn
        have hn' := sign_step_neg (signedBinary ds) d hneg hbound.2
        omega

#print axioms nested_radix_zero
#print axioms highest_code_sign
end AllSplitRank
