import Mathproofs.Combinatorics.TernaryBlockDistribution

/-!
# Digits and coefficients of packed distributions

A coefficient of a product of two packed distributions can be read back from the product of the
packed numbers: `(enc B D * enc B G / B ^ k) % B` is the coefficient `k` of `conv D G`, when the
digits of `D` and `G` and that coefficient are below `B`. The coefficient is also a finite sum
`Σ D[p] · G[k - p]` (`getD_conv_sum`). The digit of `x` at `k` is `(x / B ^ k) % B`
(`getD_digitsOf`); for `2 ^ w` it is `(x >>> w * k) % 2 ^ w`, which the kernel evaluates faster.
Nothing here refers to words.
-/

namespace PackedCoeff
open PackedConv BlockDist
open HammingCover (sumTo sumTo_congr)

theorem digitsOf_zero (B : Nat) : ∀ len, digitsOf B len 0 = List.replicate len 0
  | 0 => rfl
  | len + 1 => by simp [digitsOf, digitsOf_zero B len, List.replicate_succ]

theorem digitsOf_enc (hB : 2 ≤ B) (D : List Nat) (hD : ∀ d ∈ D, d < B) :
    ∀ len, D.length ≤ len → digitsOf B len (enc B D) = D ++ List.replicate (len - D.length) 0
  | 0, h => by
    cases D with
    | nil => rfl
    | cons d D => simp at h
  | len + 1, h => by
    cases D with
    | nil => simp [enc, digitsOf_zero]
    | cons d D =>
      have hd : d < B := hD d List.mem_cons_self
      have htail : ∀ e ∈ D, e < B := fun e he => hD e (List.mem_cons_of_mem _ he)
      have hlen : D.length ≤ len := by simp only [List.length_cons] at h; omega
      simp only [enc, digitsOf, List.length_cons, List.cons_append]
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < B), Nat.div_eq_of_lt hd, Nat.zero_add]
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      rw [digitsOf_enc hB D htail len hlen]
      have he : len + 1 - (D.length + 1) = len - D.length := by omega
      rw [he]

/-- The digit at `k` of the `len` digits of `x`. -/
theorem getD_digitsOf (B : Nat) : ∀ (len k x : Nat), k < len →
    (digitsOf B len x).getD k 0 = (x / B ^ k) % B
  | 0, k, _, h => absurd h (Nat.not_lt_zero _)
  | len + 1, 0, _, _ => by simp [digitsOf, Nat.pow_zero, Nat.div_one]
  | len + 1, k + 1, x, _ => by
    simp only [digitsOf, List.getD_cons_succ, getD_digitsOf B len k (x / B) (by omega),
      ← Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem getD_append {α : Type} : ∀ (l₁ l₂ : List α) (i : Nat) (d : α),
    (l₁ ++ l₂).getD i d = if i < l₁.length then l₁.getD i d else l₂.getD (i - l₁.length) d
  | [], l₂, i, d => by simp
  | a :: l₁, l₂, 0, d => by simp
  | a :: l₁, l₂, i + 1, d => by
    simp only [List.cons_append, List.length_cons, List.getD_cons_succ, getD_append l₁ l₂ i d]
    by_cases h : i < l₁.length
    · simp only [h, ite_true, Nat.succ_lt_succ_iff, ite_true]
    · simp only [h, ite_false, Nat.succ_lt_succ_iff, Nat.add_sub_add_right]

/-- The digit at `k` of a packed distribution; zero beyond its length. -/
theorem getD_enc (hB : 2 ≤ B) (D : List Nat) (hD : ∀ d ∈ D, d < B) (k : Nat) :
    (enc B D / B ^ k) % B = D.getD k 0 := by
  by_cases hk : k < D.length
  · have h := getD_digitsOf B D.length k (enc B D) hk
    rw [digitsOf_enc hB D hD D.length (Nat.le_refl _), getD_append] at h
    simp only [hk, ite_true] at h
    exact h.symm
  · have h := getD_digitsOf B (k + 1) k (enc B D) (Nat.lt_succ_self k)
    rw [digitsOf_enc hB D hD (k + 1) (by omega), getD_append] at h
    simp only [hk, ite_false] at h
    have h2 : (List.replicate (k + 1 - D.length) 0).getD (k - D.length) 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split
      · rfl
      · rfl
    rw [h2] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : D.length ≤ k),
      Option.getD_none]
    exact h.symm

theorem digits_lt_conv {B : Nat} {D G : List Nat} (hsum : D.sum * G.sum < B - 1) :
    ∀ c ∈ conv D G, c < B := by
  intro c hc
  have := le_sum_of_mem hc
  rw [sum_conv] at this
  omega

/-- **A coefficient of a product of packed distributions.** -/
theorem getD_enc_mul (hB : 2 ≤ B) (D G : List Nat) (hsum : D.sum * G.sum < B - 1)
    (k : Nat) :
    (enc B D * enc B G / B ^ k) % B = (conv D G).getD k 0 := by
  rw [← enc_conv]
  exact getD_enc hB _ (digits_lt_conv hsum) k

/-- `addL` preserves every coefficient. -/
theorem getD_addL : ∀ (A C : List Nat) (code : Nat),
    (addL A C).getD code 0 = A.getD code 0 + C.getD code 0
  | [], C, code => by simp [addL]
  | a :: A, [], code => by simp [addL]
  | a :: A, c :: C, 0 => by simp only [addL, List.getD_cons_zero]
  | a :: A, c :: C, code + 1 => by
    simp only [addL, List.getD_cons_succ]
    exact getD_addL A C code

/-- Multiplication by a constant preserves every coefficient. -/
theorem getD_map_mul (p : Nat) : ∀ (D : List Nat) (code : Nat),
    (D.map (p * ·)).getD code 0 = p * D.getD code 0
  | [], code => by simp
  | d :: D, 0 => by simp only [List.map_cons, List.getD_cons_zero]
  | d :: D, code + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_mul p D code

/-- A zero prepended to a distribution shifts its coefficients. -/
theorem getD_zero_cons (D : List Nat) (code : Nat) :
    (0 :: D).getD code 0 = if code = 0 then 0 else D.getD (code - 1) 0 := by
  cases code <;> simp

/-- A coefficient at `code - k`, with zero when `k` exceeds `code`. -/
def getDSub (D : List Nat) (code k : Nat) : Nat :=
  if k ≤ code then D.getD (code - k) 0 else 0

/-- A convolution coefficient, with no contribution beyond the target degree. -/
def shiftCoeff (D : List Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p :: _, 0 => p * D.getD 0 0
  | p :: P, code + 1 => p * D.getD (code + 1) 0 + shiftCoeff D P code

theorem shiftCoeff_append (D : List Nat) : ∀ (P : List Nat) (q code : Nat),
    shiftCoeff D (P ++ [q]) code = shiftCoeff D P code + q * getDSub D code P.length
  | [], q, code => by cases code <;> simp [shiftCoeff, getDSub]
  | p :: P, q, 0 => by simp [shiftCoeff, getDSub]
  | p :: P, q, code + 1 => by
    simp only [List.cons_append, List.length_cons, shiftCoeff, shiftCoeff_append D P q code]
    by_cases h : P.length ≤ code <;> simp [getDSub, h, Nat.add_assoc]

theorem shiftCoeff_range (D : List Nat) (f : Nat → Nat) : ∀ (N code : Nat),
    shiftCoeff D ((List.range N).map f) code = sumTo (fun k => f k * getDSub D code k) N
  | 0, _ => rfl
  | N + 1, code => by
    rw [List.range_succ, List.map_append, List.map_singleton, shiftCoeff_append,
      shiftCoeff_range, sumTo]
    simp

/-- A list is the list of its own digits. -/
theorem range_getD : ∀ (P : List Nat), (List.range P.length).map (fun k => P.getD k 0) = P
  | [] => rfl
  | p :: P => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.getD_cons_zero]
    congr 1
    have he : (fun k : Nat => (p :: P).getD k 0) ∘ Nat.succ = fun k => P.getD k 0 := by
      funext k
      simp
    rw [he]
    exact range_getD P

/-- `getD` of a convolution is the bounded weighted sum of the second factor's coefficients. -/
theorem getD_conv (D : List Nat) : ∀ (P : List Nat) (code : Nat),
    (conv P D).getD code 0 = shiftCoeff D P code
  | [], _ => rfl
  | p :: P, code => by
    rw [conv, getD_addL, getD_map_mul, getD_zero_cons]
    cases code with
    | zero => simp [shiftCoeff]
    | succ code =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, shiftCoeff]
      rw [getD_conv]

/-- **A convolution coefficient as a finite sum.** -/
theorem getD_conv_sum (D : List Nat) (P : List Nat) (code : Nat) :
    (conv P D).getD code 0 = sumTo (fun k => P.getD k 0 * getDSub D code k) P.length := by
  rw [getD_conv, ← shiftCoeff_range D (fun k => P.getD k 0) P.length code, range_getD]

/-- The digit at `k` below base `2 ^ w`, by a shift. -/
theorem getD_digitsOf_shift (w : Nat) : ∀ (len k x : Nat), k < len →
    (digitsOf (2 ^ w) len x).getD k 0 = (x >>> (w * k)) % 2 ^ w := by
  intro len k x h
  rw [getD_digitsOf _ len k x h, Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]

/-! ## Sums over digits -/

theorem sumTo_head (f : Nat → Nat) : ∀ n,
    sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n
  | 0 => by simp [sumTo]
  | n + 1 => by
    calc
      sumTo f (n + 1 + 1) = sumTo f (n + 1) + f (n + 1) := rfl
      _ = (f 0 + sumTo (fun i => f (i + 1)) n) + f (n + 1) := by rw [sumTo_head]
      _ = f 0 + sumTo (fun i => f (i + 1)) (n + 1) := by rw [sumTo, Nat.add_assoc]

theorem sumTo_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_le (fun i hi => h i (by omega))) (h n (by omega))

theorem sumTo_mul_right (f : Nat → Nat) (c : Nat) : ∀ n, sumTo (fun i => f i * c) n = sumTo f n * c
  | 0 => by simp [sumTo]
  | n + 1 => by rw [sumTo, sumTo, sumTo_mul_right f c n, Nat.add_mul]

/-- The digit at `i` is an element of the list. -/
theorem mem_of_getD {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  have he : l.getD i 0 = l[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp
  rw [he]
  exact List.getElem_mem h

theorem sumTo_mul_left (f : Nat → Nat) (c : Nat) : ∀ n, sumTo (fun i => c * f i) n = c * sumTo f n
  | 0 => by simp [sumTo]
  | n + 1 => by rw [sumTo, sumTo, sumTo_mul_left f c n, Nat.mul_add]

theorem sumTo_getD : ∀ (D : List Nat), sumTo (fun i => D.getD i 0) D.length = D.sum
  | [] => rfl
  | d :: D => by
    rw [List.sum_cons, List.length_cons, sumTo_head, List.getD_cons_zero,
      sumTo_congr _ _ _ (fun i _ => List.getD_cons_succ)]
    exact congrArg _ (sumTo_getD D)

theorem getD_map_range (n : Nat) (f : Nat → Nat) (i : Nat) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

/-! ## Coefficients below a bound -/

/-- The first digit of a packed distribution. -/
theorem mod_enc {B : Nat} {D : List Nat} (hd : D.getD 0 0 < B) : enc B D % B = D.getD 0 0 := by
  cases D with
  | nil => simp [enc]
  | cons d D =>
    have hd' : d < B := by simpa using hd
    show (d + B * enc B D) % B = d
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd']

/-- Division by `B ^ k` drops the first `k` digits when they are below `B`. -/
theorem enc_div_prefix (B : Nat) : ∀ (D : List Nat) (k : Nat), 0 < B →
    (∀ j ≤ k, D.getD j 0 < B) → enc B D / B ^ k = enc B (D.drop k)
  | [], k, _, _ => by cases k <;> simp [enc]
  | d :: D, 0, _, _ => by simp
  | d :: D, k + 1, hB, h => by
    have hd : d < B := by
      have := h 0 (Nat.zero_le _)
      simpa using this
    have hrest : ∀ j ≤ k, D.getD j 0 < B := fun j hj => by
      have := h (j + 1) (by omega)
      simpa only [List.getD_cons_succ] using this
    show (d + B * enc B D) / B ^ (k + 1) = enc B (D.drop k)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt hd, Nat.zero_add]
    exact enc_div_prefix B D k hB hrest

/-- The digit at `k` of a packed distribution whose digits up to `k` are below `B`. -/
theorem getD_enc_prefix (B : Nat) (D : List Nat) (k : Nat) (hB : 0 < B)
    (h : ∀ j ≤ k, D.getD j 0 < B) : (enc B D / B ^ k) % B = D.getD k 0 := by
  rw [enc_div_prefix B D k hB h]
  by_cases hk : D.length ≤ k
  · have hdrop : D.drop k = [] := List.drop_eq_nil_of_le hk
    rw [hdrop, enc, Nat.zero_mod]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]
  · have hpos : 0 < (D.drop k).length := by
      rw [List.length_drop]
      omega
    have h1 : (D.drop k).getD 0 0 = D.getD k 0 := by
      have hlen : (D.drop k).length = D.length - k := by simp
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem (by omega), List.getElem_drop]
      simp
    have hhead : (D.drop k).getD 0 0 < B := by
      rw [h1]
      exact h k (Nat.le_refl k)
    rw [mod_enc hhead, h1]

/-- **A coefficient of a product of packed distributions**, when that coefficient and all
below it are below `B`. -/
theorem getD_enc_mul_prefix (hB : 2 ≤ B) (D G : List Nat) (_hD : ∀ d ∈ D, d < B)
    (_hG : ∀ g ∈ G, g < B) (k : Nat) (hk : ∀ j ≤ k, (conv D G).getD j 0 < B) :
    (enc B D * enc B G / B ^ k) % B = (conv D G).getD k 0 := by
  rw [← enc_conv]
  exact getD_enc_prefix B _ k (by omega) hk

end PackedCoeff

#print axioms PackedCoeff.digitsOf_enc
#print axioms PackedCoeff.getD_enc
#print axioms PackedCoeff.getD_enc_mul
#print axioms PackedCoeff.getD_enc_prefix
#print axioms PackedCoeff.getD_enc_mul_prefix
#print axioms PackedCoeff.getD_conv_sum
#print axioms PackedCoeff.getD_digitsOf_shift
#print axioms PackedCoeff.sumTo_getD
#print axioms PackedCoeff.sumTo_mul_left
#print axioms PackedCoeff.mem_of_getD
