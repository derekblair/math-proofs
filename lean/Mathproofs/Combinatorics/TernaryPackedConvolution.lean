import Mathproofs.Combinatorics.HammingBurningCoverMass

/-!
# Convolutions of agreement distributions, as lists and as packed numbers

A *distribution* is a list `D` of natural numbers: `D[k]` counts the words that agree with
some centre in exactly `k` places. Words assembled from independent blocks have the
convolution (`conv`) of the block distributions. A ball of radius `r` in `H(n,3)` holds the
words with at least `n - r` agreements, which is a *tail* (`tail`).

* `tail_conv` writes a tail of `conv P D` as a weighted sum of tails of `D`. Hence
  `tail_conv_mono`: if each tail of `D` up to `T` is at most the corresponding tail of `D'`,
  the same holds after convolving both with `P`.
* `enc B D = Σ D[k] · B^k` packs a distribution into one number. By `enc_conv`, convolution
  becomes multiplication. By `ptail_enc`, `(x / B^t) % (B - 1)` reads back the tail at `t`
  whenever the total mass is below `B - 1`.
* `prune` greedily keeps a sublist that dominates every element tail by tail. `stages`
  multiplies banks of packed distributions together, pruning between factors.
  `shapeOK_sound` turns one kernel evaluation of `stages` into a bound on the tails of every
  product of bank elements (`prods`).

Nothing here refers to words. `TernaryBlockDistribution` supplies the bank elements, and
`TernaryProductHistogram` shows that ball intersections are tails of convolutions.
-/

namespace PackedConv

/-! ## Distributions as lists -/

/-- Pointwise sum, padding the shorter list with zeros. -/
def addL : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- Convolution: the coefficient list of the product of two polynomials. -/
def conv : List Nat → List Nat → List Nat
  | [], _ => []
  | p :: P, D => addL (D.map (p * ·)) (0 :: conv P D)

/-- Right-nested convolution of a list of distributions. -/
def convNest : List (List Nat) → List Nat
  | [] => [1]
  | D :: Ds => conv D (convNest Ds)

/-- `tail t D = D[t] + D[t+1] + ⋯`. -/
def tail (t : Nat) (D : List Nat) : Nat := (D.drop t).sum

/-- `shiftSum g P s = Σ_k P[k] · g (s - k)`, with truncated subtraction. -/
def shiftSum (g : Nat → Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p :: P, s => p * g s + shiftSum g P (s - 1)

theorem tail_zero (D : List Nat) : tail 0 D = D.sum := rfl

theorem tail_nil (t : Nat) : tail t [] = 0 := by
  simp [tail]

theorem tail_cons_succ (t d : Nat) (D : List Nat) : tail (t + 1) (d :: D) = tail t D := rfl

theorem tail_cons_zero (d : Nat) (D : List Nat) : tail 0 (d :: D) = d + tail 0 D := by
  simp [tail]

theorem tail_addL : ∀ (A C : List Nat) (t : Nat), tail t (addL A C) = tail t A + tail t C
  | [], C, t => by simp [addL, tail_nil]
  | x :: xs, [], t => by simp [addL, tail_nil]
  | x :: xs, y :: ys, 0 => by
    simp only [addL, tail_cons_zero, tail_addL xs ys 0]
    omega
  | x :: xs, y :: ys, t + 1 => by
    simp only [addL, tail_cons_succ]
    exact tail_addL xs ys t

theorem tail_map_mul (p : Nat) : ∀ (D : List Nat) (t : Nat),
    tail t (D.map (p * ·)) = p * tail t D
  | [], t => by simp [tail_nil]
  | d :: D, 0 => by
    simp only [List.map_cons, tail_cons_zero, tail_map_mul p D 0, Nat.mul_add]
  | d :: D, t + 1 => by
    simp only [List.map_cons, tail_cons_succ]
    exact tail_map_mul p D t

theorem tail_zero_cons (X : List Nat) (t : Nat) : tail t (0 :: X) = tail (t - 1) X := by
  cases t with
  | zero => simp [tail_cons_zero]
  | succ t => rfl

/-- A tail of a convolution, as a weighted sum of tails of the second factor. -/
theorem tail_conv (D : List Nat) : ∀ (P : List Nat) (t : Nat),
    tail t (conv P D) = shiftSum (fun s => tail s D) P t
  | [], t => by simp [conv, shiftSum, tail_nil]
  | p :: P, t => by
    simp only [conv, shiftSum, tail_addL, tail_map_mul, tail_zero_cons, tail_conv D P]

theorem shiftSum_mono {g g' : Nat → Nat} {T : Nat} (h : ∀ s, s ≤ T → g s ≤ g' s) :
    ∀ (P : List Nat) (t : Nat), t ≤ T → shiftSum g P t ≤ shiftSum g' P t
  | [], _, _ => Nat.le_refl _
  | p :: P, t, ht => Nat.add_le_add (Nat.mul_le_mul_left p (h t ht))
      (shiftSum_mono h P (t - 1) (by omega))

/-- Convolving with a fixed `P` preserves tail domination up to `T`. -/
theorem tail_conv_mono {D D' : List Nat} {T : Nat} (h : ∀ s, s ≤ T → tail s D ≤ tail s D')
    (P : List Nat) (t : Nat) (ht : t ≤ T) : tail t (conv P D) ≤ tail t (conv P D') := by
  rw [tail_conv, tail_conv]
  exact shiftSum_mono h P t ht

theorem shiftSum_zero (g : Nat → Nat) : ∀ P : List Nat, shiftSum g P 0 = P.sum * g 0
  | [] => by simp [shiftSum]
  | p :: P => by
    simp only [shiftSum, Nat.zero_sub, shiftSum_zero g P, List.sum_cons, Nat.add_mul]

theorem sum_conv (P D : List Nat) : (conv P D).sum = P.sum * D.sum := by
  rw [← tail_zero, tail_conv, shiftSum_zero]
  rfl

theorem sum_drop_le : ∀ (D : List Nat) (t : Nat), (D.drop t).sum ≤ D.sum
  | [], _ => by simp
  | d :: D, 0 => Nat.le_refl _
  | d :: D, t + 1 => by
    simp only [List.drop_succ_cons, List.sum_cons]
    have := sum_drop_le D t
    omega

/-! ## Packed distributions -/

/-- `enc B D = Σ D[k] · B^k`. -/
def enc (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: D => d + B * enc B D

theorem enc_addL (B : Nat) : ∀ A C : List Nat, enc B (addL A C) = enc B A + enc B C
  | [], C => by simp [addL, enc]
  | x :: xs, [] => by simp [addL, enc]
  | x :: xs, y :: ys => by
    simp only [addL, enc, enc_addL B xs ys, Nat.mul_add]
    omega

theorem enc_map_mul (B p : Nat) : ∀ D : List Nat, enc B (D.map (p * ·)) = p * enc B D
  | [] => by simp [enc]
  | d :: D => by
    simp only [List.map_cons, enc, enc_map_mul B p D, Nat.mul_add, Nat.mul_left_comm B p]

/-- Convolution is multiplication of packed numbers. -/
theorem enc_conv (B : Nat) (D : List Nat) : ∀ P : List Nat, enc B (conv P D) = enc B P * enc B D
  | [] => by simp [conv, enc]
  | p :: P => by
    simp only [conv, enc_addL, enc_map_mul, enc, enc_conv B D P, Nat.zero_add, Nat.add_mul,
      Nat.mul_assoc]

theorem enc_div {B : Nat} (hB : 0 < B) : ∀ (D : List Nat), (∀ d ∈ D, d < B) →
    ∀ t, enc B D / B ^ t = enc B (D.drop t)
  | D, _, 0 => by simp
  | [], _, t + 1 => by simp [enc]
  | d :: D, h, t + 1 => by
    have hd : d < B := h d List.mem_cons_self
    have hD : ∀ e ∈ D, e < B := fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 : (d + B * enc B D) / B = enc B D := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    simp only [enc, List.drop_succ_cons]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, h1]
    exact enc_div hB D hD t

theorem enc_mod {B : Nat} (hB : 2 ≤ B) : ∀ D : List Nat, enc B D % (B - 1) = D.sum % (B - 1)
  | [] => rfl
  | d :: D => by
    have hm : B * enc B D = (B - 1) * enc B D + enc B D := by
      have hB' : B - 1 + 1 = B := by omega
      calc B * enc B D = (B - 1 + 1) * enc B D := by rw [hB']
        _ = (B - 1) * enc B D + enc B D := Nat.succ_mul _ _
    have e : d + B * enc B D = (d + enc B D) + (B - 1) * enc B D := by omega
    simp only [enc, List.sum_cons]
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mod, enc_mod hB D, ← Nat.add_mod]

/-- The tail at `t` of a packed distribution. -/
def ptail (B t x : Nat) : Nat := (x / B ^ t) % (B - 1)

theorem le_sum_of_mem : ∀ {D : List Nat} {d : Nat}, d ∈ D → d ≤ D.sum
  | [], _, h => absurd h (by simp)
  | e :: D, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_of_mem h
      simp only [List.sum_cons]
      omega

theorem ptail_enc {B : Nat} (hB : 2 ≤ B) {D : List Nat} (hD : D.sum < B - 1) (t : Nat) :
    ptail B t (enc B D) = tail t D := by
  have hlt : ∀ d ∈ D, d < B := by
    intro d hd
    have := le_sum_of_mem hd
    omega
  unfold ptail tail
  rw [enc_div (by omega) D hlt t, enc_mod hB]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (sum_drop_le D t) hD)

/-! ## Domination of packed distributions -/

/-- `domN B T x y`: every tail of `x` up to `T` is at most the same tail of `y`. -/
def domN (B T x y : Nat) : Bool :=
  (List.range (T + 1)).all fun t => decide (ptail B t x ≤ ptail B t y)

theorem domN_iff {B T x y : Nat} : domN B T x y = true ↔ ∀ t, t ≤ T → ptail B t x ≤ ptail B t y := by
  simp only [domN, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h t ht => h t (by omega), fun h t ht => h t (by omega)⟩

theorem domN_refl (B T x : Nat) : domN B T x x = true :=
  domN_iff.mpr fun _ _ => Nat.le_refl _

theorem domN_trans {B T x y z : Nat} (h1 : domN B T x y = true) (h2 : domN B T y z = true) :
    domN B T x z = true :=
  domN_iff.mpr fun t ht => Nat.le_trans (domN_iff.mp h1 t ht) (domN_iff.mp h2 t ht)

/-- `x` packs a distribution of total mass `τ`. -/
def Valid (B τ x : Nat) : Prop := ∃ D : List Nat, x = enc B D ∧ D.sum = τ

theorem valid_mul {B τ σ q y : Nat} (hq : Valid B τ q) (hy : Valid B σ y) :
    Valid B (τ * σ) (q * y) := by
  obtain ⟨Q, rfl, hQ⟩ := hq
  obtain ⟨Y, rfl, hY⟩ := hy
  exact ⟨conv Q Y, (enc_conv B Y Q).symm, by rw [sum_conv, hQ, hY]⟩

/-- Multiplying by a packed distribution preserves domination. -/
theorem domN_mul {B T τ σ q y z : Nat} (hB : 2 ≤ B) (hσ : σ < B - 1) (hτσ : τ * σ < B - 1)
    (hq : Valid B τ q) (hy : Valid B σ y) (hz : Valid B σ z) (h : domN B T y z = true) :
    domN B T (q * y) (q * z) = true := by
  obtain ⟨Q, rfl, hQ⟩ := hq
  obtain ⟨Y, rfl, hY⟩ := hy
  obtain ⟨Z, rfl, hZ⟩ := hz
  have hYZ : ∀ s, s ≤ T → tail s Y ≤ tail s Z := by
    intro s hs
    have := domN_iff.mp h s hs
    rwa [ptail_enc hB (by omega), ptail_enc hB (by omega)] at this
  apply domN_iff.mpr
  intro t ht
  rw [← enc_conv, ← enc_conv, ptail_enc hB (by rw [sum_conv, hQ, hY]; exact hτσ),
    ptail_enc hB (by rw [sum_conv, hQ, hZ]; exact hτσ)]
  exact tail_conv_mono hYZ Q t ht

/-! ## Pruning -/

/-- Keep an element unless an element kept earlier dominates it. -/
def prune (dom : Nat → Nat → Bool) (L : List Nat) : List Nat :=
  L.foldl (fun kept x => if kept.any (dom x) then kept else x :: kept) []

theorem prune_foldl (dom : Nat → Nat → Bool) (hrefl : ∀ x, dom x x = true) :
    ∀ (L kept : List Nat),
      (∀ y ∈ L.foldl (fun kept x => if kept.any (dom x) then kept else x :: kept) kept,
        y ∈ kept ∨ y ∈ L) ∧
      (∀ y ∈ kept, y ∈ L.foldl (fun kept x => if kept.any (dom x) then kept else x :: kept) kept) ∧
      (∀ x ∈ L, ∃ y ∈ L.foldl (fun kept x => if kept.any (dom x) then kept else x :: kept) kept,
        dom x y = true)
  | [], kept => ⟨fun y hy => Or.inl hy, fun _ hy => hy, fun _ hx => absurd hx (by simp)⟩
  | x :: L, kept => by
    simp only [List.foldl_cons]
    split
    · next hany =>
      obtain ⟨h1, h2, h3⟩ := prune_foldl dom hrefl L kept
      refine ⟨fun y hy => ?_, h2, fun z hz => ?_⟩
      · rcases h1 y hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hz with rfl | hz
        · obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hany
          exact ⟨y, h2 y hy, hxy⟩
        · exact h3 z hz
    · obtain ⟨h1, h2, h3⟩ := prune_foldl dom hrefl L (x :: kept)
      refine ⟨fun y hy => ?_, fun y hy => h2 y (List.mem_cons_of_mem _ hy), fun z hz => ?_⟩
      · rcases h1 y hy with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨z, h2 z List.mem_cons_self, hrefl z⟩
        · exact h3 z hz

theorem mem_of_mem_prune {dom : Nat → Nat → Bool} (hrefl : ∀ x, dom x x = true)
    {L : List Nat} {y : Nat} (hy : y ∈ prune dom L) : y ∈ L := by
  rcases (prune_foldl dom hrefl L []).1 y hy with h | h
  · simp at h
  · exact h

theorem prune_dominates {dom : Nat → Nat → Bool} (hrefl : ∀ x, dom x x = true)
    {L : List Nat} {x : Nat} (hx : x ∈ L) : ∃ y ∈ prune dom L, dom x y = true :=
  (prune_foldl dom hrefl L []).2.2 x hx

/-! ## Products of banks -/

/-- Two lists of equal length, related entry by entry. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Forall2 R as bs →
      Forall2 R (a :: as) (b :: bs)

/-- All products `q₁ ⋯ q_r` with `qᵢ` from the `i`-th bank. -/
def prods : List (List Nat) → List Nat
  | [] => [1]
  | b :: bs => b.flatMap fun q => (prods bs).map (q * ·)

/-- The products again, but pruned before each multiplication. -/
def stages (dom : Nat → Nat → Bool) : List (List Nat) → List Nat
  | [] => [1]
  | b :: bs => b.flatMap fun q => (prune dom (stages dom bs)).map (q * ·)

theorem mem_mulMap {b L : List Nat} {x : Nat} :
    x ∈ b.flatMap (fun q => L.map (q * ·)) ↔ ∃ q ∈ b, ∃ y ∈ L, x = q * y := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, y, hy, rfl⟩
    exact ⟨q, hq, y, hy, rfl⟩
  · rintro ⟨q, hq, y, hy, rfl⟩
    exact ⟨q, hq, y, hy, rfl⟩

/-- Every product of bank elements is dominated by an element of `stages`. -/
theorem stages_sound {B T : Nat} (hB : 2 ≤ B) :
    ∀ (banks : List (List Nat)) (τs : List Nat),
      Forall2 (fun b τ => ∀ q ∈ b, Valid B τ q) banks τs → (∀ τ ∈ τs, 1 ≤ τ) →
      τs.prod < B - 1 →
      (∀ x ∈ prods banks, Valid B τs.prod x) ∧
      (∀ s ∈ stages (domN B T) banks, Valid B τs.prod s) ∧
      ∀ x ∈ prods banks, ∃ s ∈ stages (domN B T) banks, domN B T x s = true
  | [], [], _, _, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> simp only [prods, stages, List.mem_singleton] at hx <;>
      subst hx
    · exact ⟨[1], rfl, rfl⟩
    · exact ⟨[1], rfl, rfl⟩
    · exact ⟨1, List.mem_singleton_self 1, domN_refl B T 1⟩
  | b :: bs, τ :: τs, Forall2.cons hb hrest, hpos, hprod => by
    have hτ : 1 ≤ τ := hpos τ List.mem_cons_self
    have hpos' : ∀ σ ∈ τs, 1 ≤ σ := fun σ hσ => hpos σ (List.mem_cons_of_mem _ hσ)
    rw [List.prod_cons] at hprod ⊢
    have hle : τs.prod ≤ τ * τs.prod := Nat.le_mul_of_pos_left _ hτ
    obtain ⟨ih1, ih2, ih3⟩ := stages_sound hB bs τs hrest hpos' (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := mem_mulMap.mp hx
      exact valid_mul (hb q hq) (ih1 y hy)
    · intro s hs
      obtain ⟨q, hq, y, hy, rfl⟩ := mem_mulMap.mp hs
      exact valid_mul (hb q hq) (ih2 y (mem_of_mem_prune (domN_refl B T) hy))
    · intro x hx
      obtain ⟨q, hq, y, hy, rfl⟩ := mem_mulMap.mp hx
      obtain ⟨s, hs, hys⟩ := ih3 y hy
      obtain ⟨s', hs', hss'⟩ := prune_dominates (domN_refl B T) hs
      refine ⟨q * s', mem_mulMap.mpr ⟨q, hq, s', hs', rfl⟩, ?_⟩
      exact domN_mul hB (by omega) hprod (hb q hq) (ih1 y hy)
        (ih2 s' (mem_of_mem_prune (domN_refl B T) hs')) (domN_trans hys hss')

/-- Every tail from `T0` on, up to `T0 + |bound| - 1`, is within `bound`. -/
def boundOK (B T0 : Nat) (bound : List Nat) (x : Nat) : Bool :=
  (List.range bound.length).all fun i => decide (ptail B (T0 + i) x ≤ bound.getD i 0)

/-- The kernel check for one shape: every pruned product meets the bound. -/
def shapeOK (B T T0 : Nat) (banks : List (List Nat)) (bound : List Nat) : Bool :=
  (stages (domN B T) banks).all (boundOK B T0 bound)

theorem shapeOK_sound {B T T0 : Nat} (hB : 2 ≤ B) {banks : List (List Nat)} {τs : List Nat}
    {bound : List Nat} (hv : Forall2 (fun b τ => ∀ q ∈ b, Valid B τ q) banks τs)
    (hpos : ∀ τ ∈ τs, 1 ≤ τ) (hprod : τs.prod < B - 1) (hT : T0 + bound.length ≤ T + 1)
    (hok : shapeOK B T T0 banks bound = true) :
    ∀ x ∈ prods banks, ∀ i, i < bound.length → ptail B (T0 + i) x ≤ bound.getD i 0 := by
  intro x hx i hi
  obtain ⟨_, _, h3⟩ := stages_sound (T := T) hB banks τs hv hpos hprod
  obtain ⟨s, hs, hxs⟩ := h3 x hx
  have hb := List.all_eq_true.mp hok s hs
  simp only [boundOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
  exact Nat.le_trans (domN_iff.mp hxs (T0 + i) (by omega)) (hb i hi)

/-! ## Products of packed block distributions -/

theorem enc_convNest (B : Nat) : ∀ Ds : List (List Nat),
    enc B (convNest Ds) = (Ds.map (enc B)).prod
  | [] => by simp [convNest, enc]
  | D :: Ds => by
    simp only [convNest, enc_conv, List.map_cons, List.prod_cons, enc_convNest B Ds]

theorem enc_mem_prods {B : Nat} : ∀ {Ds : List (List Nat)} {banks : List (List Nat)},
    Forall2 (fun D b => enc B D ∈ b) Ds banks → enc B (convNest Ds) ∈ prods banks
  | [], [], Forall2.nil => by simp [convNest, prods, enc]
  | D :: Ds, b :: bs, Forall2.cons hD hrest => by
    rw [enc_convNest, List.map_cons, List.prod_cons, ← enc_convNest]
    exact mem_mulMap.mpr ⟨enc B D, hD, enc B (convNest Ds), enc_mem_prods hrest, rfl⟩

theorem sum_convNest : ∀ Ds : List (List Nat), (convNest Ds).sum = (Ds.map List.sum).prod
  | [] => by simp [convNest]
  | D :: Ds => by
    simp only [convNest, sum_conv, sum_convNest Ds, List.map_cons, List.prod_cons]

theorem prod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y l =>
    simp only [List.prod_cons]
    exact Nat.mul_left_comm y x l.prod
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Tails of a product of distributions do not depend on the order of the factors. -/
theorem tail_convNest_perm {Ds Es : List (List Nat)} (hp : Ds.Perm Es) (t : Nat) :
    tail t (convNest Ds) = tail t (convNest Es) := by
  have hB : 2 ≤ (convNest Ds).sum + 2 := Nat.le_add_left 2 _
  have hsD : (convNest Ds).sum < (convNest Ds).sum + 2 - 1 := by omega
  have hsE : (convNest Es).sum < (convNest Ds).sum + 2 - 1 := by
    rw [sum_convNest Es, ← prod_perm (List.Perm.map List.sum hp), ← sum_convNest Ds]
    omega
  rw [← ptail_enc hB hsD, ← ptail_enc hB hsE, enc_convNest, enc_convNest,
    prod_perm (List.Perm.map (enc ((convNest Ds).sum + 2)) hp)]

end PackedConv

#print axioms PackedConv.tail_conv_mono
#print axioms PackedConv.ptail_enc
#print axioms PackedConv.shapeOK_sound
#print axioms PackedConv.enc_mem_prods
#print axioms PackedConv.tail_convNest_perm
