import MathProofs.PosetSharedMiddle.ACPP.Fishburn

/-!
# Positions in linear extensions: [BFT95, Lemma 3.5] and the inequality (**) of [BFT95, §3]

For a finite subset `C` of a poset and an element `z`, `posCount C z k` is the number of linear
extensions of `C` with `z` in position `k`, counted from `0`: `S_{k+1}(C, z)` in [BFT95, §3],
and `f_{k+1}(C)` in the proof of [BFT95, Theorem 3.2]. `rposCount C x k` counts those with `x`
in position `k` from the end.

* `posCount_ratio_mono`: [BFT95, Lemma 3.5]. If `z` is minimal in `Y` and `Z ⊆ Y` is an up-set
  of `Y` with `z ∈ Z`, then `S₂(Z, z)/S₁(Z, z) ≤ S₂(Y, z)/S₁(Y, z)`, multiplied out. The proof
  is BFT's: `S₁ - S₂` is a sum over the elements `v` whose only lower element is `z`, and
  Fishburn's inequality compares the terms.
* `posCount_cross`: the inequality (**) of [BFT95, §3], `f₁(A) f₂(B) ≤ f₂(A ∪ B) f₁(A ∩ B)`
  for up-sets `A, B`, by BFT's cases: `f₁(A) = 0` or `f₂(B) = 0`; `B` has exactly one element
  `v` below `z` (Fishburn's inequality); `z` is minimal in `B` (Lemma 3.5 and Fishburn's
  inequality).
* `rposCount_cross`: the same for positions from the end and down-sets, by passing to the dual
  order ("by symmetry", [BFT95, §3]).
-/

namespace PosetSharedMiddle

open Finset OrderDual

variable {Q : Type*} [PartialOrder Q] [DecidableEq Q] [DecidableLT Q]

/-- The number of linear extensions of `C` with `z` in position `k`, counted from `0`. -/
noncomputable def posCount (C : Finset Q) (z : Q) (k : ℕ) : ℕ :=
  #{l ∈ listExts C | l[k]? = some z}

/-- The number of linear extensions of `C` with `x` in position `k` from the end, counted from
`0`. -/
noncomputable def rposCount (C : Finset Q) (x : Q) (k : ℕ) : ℕ :=
  #{l ∈ listExts C | l.reverse[k]? = some x}

theorem mem_minElts_erase {C : Finset Q} {w z : Q} :
    z ∈ minElts (C.erase w) ↔ z ≠ w ∧ z ∈ C ∧ ∀ u ∈ C, u ≠ w → ¬ u < z := by
  simp only [mem_minElts, mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun u hu huw => h3 u ⟨huw, hu⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun u ⟨huw, hu⟩ => h3 u hu huw⟩

theorem posCount_eq_zero_of_notMem {C : Finset Q} {z : Q} (hz : z ∉ C) (k : ℕ) :
    posCount C z k = 0 := by
  rw [posCount, card_eq_zero, filter_eq_empty_iff]
  intro l hl hk
  exact hz (((mem_listExts.1 hl).2.1 z).1 (List.mem_of_getElem? hk))

/-- `S₁(C, z)`: `z` comes first iff it is minimal, and then the rest is a linear extension of
`C \ {z}`. -/
theorem posCount_zero (C : Finset Q) (z : Q) :
    posCount C z 0 = if z ∈ minElts C then extCount (C.erase z) else 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [posCount, listExts_empty, minElts]
  rw [posCount, card_filter_listExts hC]
  trans ∑ w ∈ minElts C, if w = z then extCount (C.erase w) else 0
  · refine sum_congr rfl fun w _ => ?_
    by_cases h : w = z
    · subst h
      simp [extCount]
    · simp [h]
  · exact sum_ite_eq' _ _ _

/-- Counting by the first element: `S_{k+2}(C, z) = ∑_{w minimal} S_{k+1}(C \ {w}, z)`. -/
theorem posCount_succ (C : Finset Q) (z : Q) (k : ℕ) :
    posCount C z (k + 1) = ∑ w ∈ minElts C, posCount (C.erase w) z k := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [posCount, listExts_empty, minElts]
  rw [posCount, card_filter_listExts hC]
  simp only [List.getElem?_cons_succ]
  rfl

theorem posCount_zero_of_mem {C : Finset Q} {z : Q} (hz : z ∈ minElts C) :
    posCount C z 0 = extCount (C.erase z) := by
  rw [posCount_zero, ite_eq_left hz]

/-- `S₂(C, z)` for `z` minimal in `C`: the first element is another minimal element `w`. -/
theorem posCount_one_eq_sum {C : Finset Q} {z : Q} (hz : z ∈ minElts C) :
    posCount C z 1 = ∑ w ∈ (minElts C).erase z, extCount ((C.erase z).erase w) := by
  rw [posCount_succ, ← add_sum_erase _ _ hz, posCount_eq_zero_of_notMem (notMem_erase z C),
    zero_add]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hwz, -⟩ := mem_erase.1 hw
  obtain ⟨hzC, hzmin⟩ := mem_minElts.1 hz
  rw [posCount_zero_of_mem (mem_minElts_erase.2 ⟨Ne.symm hwz, hzC, fun u hu _ => hzmin u hu⟩),
    erase_right_comm]

/-- `S₂(C, z)` when `v` is the only element of `C` below `z`: `v` comes first. -/
theorem posCount_one_of_unique {C : Finset Q} {v z : Q} (hv : v ∈ C) (hvz : v < z)
    (hz : z ∈ C) (huniq : ∀ u ∈ C, u < z → u = v) :
    posCount C z 1 = extCount ((C.erase v).erase z) := by
  have hvmin : v ∈ minElts C := mem_minElts.2 ⟨hv, fun u hu huv => by
    have := huniq u hu (huv.trans hvz)
    subst this
    exact lt_irrefl _ huv⟩
  rw [posCount_succ, ← add_sum_erase _ _ hvmin, sum_eq_zero, add_zero]
  · rw [posCount_zero_of_mem (mem_minElts_erase.2 ⟨hvz.ne', hz,
      fun u hu huv hlt => huv (huniq u hu hlt)⟩)]
  · intro w hw
    obtain ⟨hwv, -⟩ := mem_erase.1 hw
    rw [posCount_zero, ite_eq_right]
    intro hzw
    exact (mem_minElts_erase.1 hzw).2.2 v hv (Ne.symm hwv) hvz

/-- `S₂(C, z) = 0` when two elements of `C` lie below `z`. -/
theorem posCount_one_eq_zero {C : Finset Q} {u v z : Q} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    (huz : u < z) (hvz : v < z) : posCount C z 1 = 0 := by
  rw [posCount_succ]
  refine sum_eq_zero fun w _ => ?_
  rw [posCount_zero, ite_eq_right]
  intro hzw
  obtain ⟨-, -, hmin⟩ := mem_minElts_erase.1 hzw
  by_cases huw : u = w
  · subst huw
    exact hmin v hv (Ne.symm huv) hvz
  · exact hmin u hu huw huz

/-- The elements of `C` above `z` whose only lower element in `C` is `z`: `V(C)` in [BFT95,
proof of Lemma 3.5]. -/
def soleCovers (C : Finset Q) (z : Q) : Finset Q :=
  {w ∈ C | z < w ∧ ∀ u ∈ C, u ≠ z → ¬ u < w}

theorem mem_soleCovers {C : Finset Q} {z w : Q} :
    w ∈ soleCovers C z ↔ w ∈ C ∧ z < w ∧ ∀ u ∈ C, u ≠ z → ¬ u < w := by
  rw [soleCovers, mem_filter]

/-- `S₁(C, z) = S₂(C, z) + ∑_{v ∈ V(C)} L(C \ {z, v})` ([BFT95, proof of Lemma 3.5]): the
element after `z` is minimal in `C \ {z}`, and either minimal in `C` or in `V(C)`. -/
theorem posCount_zero_eq_add {C : Finset Q} {z : Q} (hz : z ∈ minElts C)
    (hne : (C.erase z).Nonempty) :
    posCount C z 0 = posCount C z 1 + ∑ w ∈ soleCovers C z, extCount ((C.erase z).erase w) := by
  rw [posCount_zero_of_mem hz, posCount_one_eq_sum hz, extCount_eq_sum hne,
    ← sum_filter_add_sum_filter_not (minElts (C.erase z)) (fun w => ¬ z < w)]
  obtain ⟨hzC, hzmin⟩ := mem_minElts.1 hz
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext w
    rw [mem_filter, mem_minElts_erase, mem_erase, mem_minElts]
    constructor
    · rintro ⟨⟨hwz, hwC, hmin⟩, hzw⟩
      refine ⟨hwz, hwC, fun u hu hlt => ?_⟩
      by_cases huz : u = z
      · subst huz
        exact hzw hlt
      · exact hmin u hu huz hlt
    · rintro ⟨hwz, hwC, hmin⟩
      exact ⟨⟨hwz, hwC, fun u hu _ => hmin u hu⟩, hmin z hzC⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [mem_filter, mem_minElts_erase, not_not, mem_soleCovers]
    constructor
    · rintro ⟨⟨-, hwC, hmin⟩, hzw⟩
      exact ⟨hwC, hzw, hmin⟩
    · rintro ⟨hwC, hzw, hmin⟩
      exact ⟨⟨fun h => lt_irrefl z (h ▸ hzw), hwC, hmin⟩, hzw⟩

omit [PartialOrder Q] [DecidableLT Q] in
theorem erase_inter_erase (s t : Finset Q) (a : Q) : s.erase a ∩ t.erase a = (s ∩ t).erase a := by
  ext u
  simp only [mem_inter, mem_erase]
  tauto

variable [Fintype Q]

/-- **[BFT95, Lemma 3.5]**: if `z` is minimal in `Y` and `Z ⊆ Y` is an up-set of `Y` with
`z ∈ Z`, then `S₂(Z, z)/S₁(Z, z) ≤ S₂(Y, z)/S₁(Y, z)`. -/
theorem posCount_ratio_mono {Y Z : Finset Q} {z : Q} (hZY : Z ⊆ Y) (hzZ : z ∈ Z)
    (hzY : z ∈ minElts Y) (hup : ∀ a ∈ Z, ∀ b ∈ Y, a < b → b ∈ Z) :
    posCount Z z 1 * posCount Y z 0 ≤ posCount Y z 1 * posCount Z z 0 := by
  have hzZ' : z ∈ minElts Z :=
    mem_minElts.2 ⟨hzZ, fun u hu => (mem_minElts.1 hzY).2 u (hZY hu)⟩
  rcases (Z.erase z).eq_empty_or_nonempty with hZe | hZne
  · -- `Z = {z}`, so `S₂(Z, z) = 0`.
    have h0 : posCount Z z 1 = 0 := by
      rw [posCount_one_eq_sum hzZ']
      refine sum_eq_zero fun w hw => absurd ?_ (notMem_empty w)
      rw [← hZe]
      exact mem_erase.2 ⟨(mem_erase.1 hw).1, minElts_subset Z (mem_erase.1 hw).2⟩
    rw [h0, zero_mul]
    exact Nat.zero_le _
  have hYne : (Y.erase z).Nonempty := hZne.mono (erase_subset_erase z hZY)
  -- `V(Y) ⊆ V(Z)`.
  have hV : soleCovers Y z ⊆ soleCovers Z z := by
    intro w hw
    rw [mem_soleCovers] at hw ⊢
    exact ⟨hup z hzZ w hw.1 hw.2.1, hw.2.1, fun u hu => hw.2.2 u (hZY hu)⟩
  -- For `v ∈ V(Y)`: `L(Y \ {z, v}) L(Z \ {z}) ≤ L(Z \ {z, v}) L(Y \ {z})`, by Fishburn.
  have hterm : ∀ w ∈ soleCovers Y z,
      extCount ((Y.erase z).erase w) * extCount (Z.erase z) ≤
        extCount ((Z.erase z).erase w) * extCount (Y.erase z) := by
    intro w hw
    obtain ⟨hwY, hzw, hwmin⟩ := mem_soleCovers.1 hw
    have hwZ : w ∈ Z := hup z hzZ w hwY hzw
    have hF := fishburn_weak (V := Z.erase z) (W := (Y.erase z).erase w)
      (fun a ha b hb hab => by
        simp only [mem_erase] at ha hb ⊢
        exact ⟨hb.2.1, hup a ha.2 b hb.2.2 hab⟩)
      (fun a ha b hb hab => by
        simp only [mem_erase] at ha hb ⊢
        refine ⟨fun hbw => ?_, hb.1, hZY hb.2⟩
        subst hbw
        exact hwmin a ha.2.2 ha.2.1 hab)
    have hI : Z.erase z ∩ (Y.erase z).erase w = (Z.erase z).erase w := by
      ext u
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨⟨hu1, hu2⟩, hu3, -, -⟩
        exact ⟨hu3, hu1, hu2⟩
      · rintro ⟨hu3, hu1, hu2⟩
        exact ⟨⟨hu1, hu2⟩, hu3, hu1, hZY hu2⟩
    have hU : Z.erase z ∪ (Y.erase z).erase w = Y.erase z := by
      ext u
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨hu1, hu2⟩ | ⟨-, hu1, hu2⟩)
        · exact ⟨hu1, hZY hu2⟩
        · exact ⟨hu1, hu2⟩
      · rintro ⟨hu1, hu2⟩
        by_cases huw : u = w
        · exact Or.inl ⟨hu1, huw ▸ hwZ⟩
        · exact Or.inr ⟨huw, hu1, hu2⟩
    rw [hI, hU] at hF
    rw [mul_comm]
    exact hF
  have hh : (∑ w ∈ soleCovers Y z, extCount ((Y.erase z).erase w)) * posCount Z z 0 ≤
      (∑ w ∈ soleCovers Z z, extCount ((Z.erase z).erase w)) * posCount Y z 0 := by
    rw [posCount_zero_of_mem hzY, posCount_zero_of_mem hzZ', sum_mul, sum_mul]
    exact (sum_le_sum hterm).trans (sum_le_sum_of_subset_of_nonneg hV fun _ _ _ => Nat.zero_le _)
  -- `S₁ = S₂ + h` for `Y` and `Z`.
  rw [posCount_zero_eq_add hzY hYne, posCount_zero_eq_add hzZ' hZne] at hh ⊢
  nlinarith [hh]

/-- **The inequality (**) of [BFT95, §3]**: for up-sets `A, B`,
`f₁(A) f₂(B) ≤ f₂(A ∪ B) f₁(A ∩ B)`, where `f_j(C)` counts the linear extensions of `C` with `z`
in position `j`. -/
theorem posCount_cross {A B : Finset Q} (hA : ∀ a ∈ A, ∀ b, a < b → b ∈ A)
    (hB : ∀ a ∈ B, ∀ b, a < b → b ∈ B) (z : Q) :
    posCount A z 0 * posCount B z 1 ≤ posCount (A ∪ B) z 1 * posCount (A ∩ B) z 0 := by
  -- `f₁(A) = 0` unless `z` is minimal in `A`, and `f₂(B) = 0` unless `z ∈ B`.
  by_cases hzA : z ∈ minElts A
  swap
  · rw [posCount_zero, ite_eq_right hzA, zero_mul]
    exact Nat.zero_le _
  by_cases hzB : z ∈ B
  swap
  · rw [posCount_eq_zero_of_notMem hzB, mul_zero]
    exact Nat.zero_le _
  obtain ⟨hzA', hAmin⟩ := mem_minElts.1 hzA
  have hzI : z ∈ minElts (A ∩ B) :=
    mem_minElts.2 ⟨mem_inter.2 ⟨hzA', hzB⟩, fun u hu => hAmin u (mem_inter.1 hu).1⟩
  by_cases hD : ∃ v ∈ B, v < z
  · obtain ⟨v, hvB, hvz⟩ := hD
    have hvA : v ∉ A := fun h => hAmin v h hvz
    by_cases huniq : ∀ u ∈ B, u < z → u = v
    · -- `v` is the only element of `B` below `z`: Fishburn's inequality.
      have hU1 := posCount_one_of_unique (mem_union_right A hvB) hvz (mem_union_right A hzB)
        fun u hu huz => (mem_union.1 hu).elim (fun h => absurd huz (hAmin u h))
          fun h => huniq u h huz
      rw [posCount_zero_of_mem hzA, posCount_one_of_unique hvB hvz hzB huniq, hU1,
        posCount_zero_of_mem hzI]
      have hF := fishburn_weak (V := A.erase z) (W := (B.erase v).erase z)
        (fun a ha b hb hab => by
          simp only [mem_erase] at ha hb ⊢
          exact ⟨hb.1, hA a ha.2 b hab⟩)
        (fun a ha b hb hab => by
          simp only [mem_erase] at ha hb ⊢
          refine ⟨hb.1, fun hbv => ?_, hB a ha.2.2 b hab⟩
          subst hbv
          exact ha.2.1 (huniq a ha.2.2 (hab.trans hvz)))
      have h1 : A.erase z ∩ (B.erase v).erase z = (A ∩ B).erase z := by
        ext u
        simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, -, -, h3⟩
          exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, h1, fun h => hvA (h ▸ h2), h3⟩
      have h2 : A.erase z ∪ (B.erase v).erase z = ((A ∪ B).erase v).erase z := by
        ext u
        simp only [mem_union, mem_erase]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, fun h => hvA (h ▸ h2), Or.inl h2⟩
          · exact ⟨h1, h2, Or.inr h3⟩
        · rintro ⟨h1, h2, h3 | h3⟩
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h1, h2, h3⟩
      rw [h1, h2] at hF
      rw [mul_comm (extCount (((A ∪ B).erase v).erase z))]
      exact hF
    · -- Two elements of `B` lie below `z`: `f₂(B) = 0`.
      obtain ⟨u, huB, huz, huv⟩ : ∃ u ∈ B, u < z ∧ u ≠ v := by
        by_contra hcon
        exact huniq fun u hu huz => by_contra fun huv => hcon ⟨u, hu, huz, huv⟩
      rw [posCount_one_eq_zero huB hvB huv huz hvz, mul_zero]
      exact Nat.zero_le _
  · -- `z` is minimal in `B`: [BFT95, Lemma 3.5] and Fishburn's inequality.
    have hDn : ∀ u ∈ B, ¬ u < z := fun u hu huz => hD ⟨u, hu, huz⟩
    have hzB' : z ∈ minElts B := mem_minElts.2 ⟨hzB, hDn⟩
    have hzU : z ∈ minElts (A ∪ B) := mem_minElts.2 ⟨mem_union_left B hzA', fun u hu =>
      (mem_union.1 hu).elim (hAmin u) (hDn u)⟩
    have h35 := posCount_ratio_mono (Y := A ∪ B) (Z := B) subset_union_right hzB hzU
      fun a ha b _ hab => hB a ha b hab
    have hF := fishburn_weak (V := A.erase z) (W := B.erase z)
      (fun a ha b hb hab => mem_erase.2 ⟨(mem_erase.1 hb).1, hA a (mem_erase.1 ha).2 b hab⟩)
      (fun a ha b hb hab => mem_erase.2 ⟨(mem_erase.1 hb).1, hB a (mem_erase.1 ha).2 b hab⟩)
    rw [erase_inter_erase, ← erase_union_distrib, ← posCount_zero_of_mem hzA,
      ← posCount_zero_of_mem hzB', ← posCount_zero_of_mem hzI, ← posCount_zero_of_mem hzU] at hF
    have hpos : 0 < posCount B z 0 := by
      rw [posCount_zero_of_mem hzB']
      exact extCount_pos _
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc posCount A z 0 * posCount B z 1 * posCount B z 0
        = posCount A z 0 * posCount B z 0 * posCount B z 1 := by ring
      _ ≤ posCount (A ∩ B) z 0 * posCount (A ∪ B) z 0 * posCount B z 1 :=
          Nat.mul_le_mul_right _ hF
      _ = posCount (A ∩ B) z 0 * (posCount B z 1 * posCount (A ∪ B) z 0) := by ring
      _ ≤ posCount (A ∩ B) z 0 * (posCount (A ∪ B) z 1 * posCount B z 0) :=
          Nat.mul_le_mul_left _ h35
      _ = posCount (A ∪ B) z 1 * posCount (A ∩ B) z 0 * posCount B z 0 := by ring

omit [Fintype Q] in
/-- Positions from the end in `Q` are positions from the start in the dual order. -/
theorem rposCount_eq_posCount_toDual (C : Finset Q) (x : Q) (k : ℕ) :
    rposCount C x k = posCount (C.map toDual.toEmbedding) (toDual x) k := by
  rw [rposCount, posCount, ← card_filter_listExts_toDual C fun l => l.reverse[k]? = some x]
  congr 1
  refine filter_congr fun l _ => ?_
  rw [List.reverse_reverse, List.getElem?_map]
  rcases l[k]? with _ | a
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · rintro rfl
      rfl

/-- **(**) for positions from the end** ("by symmetry", [BFT95, §3]): for down-sets `S, S'`,
`g₁(S) g₂(S') ≤ g₂(S ∪ S') g₁(S ∩ S')`, where `g_i(S)` counts the linear extensions of `S`
with `x` in position `i` from the end. -/
theorem rposCount_cross {S S' : Finset Q} (hS : ∀ a ∈ S, ∀ b, b < a → b ∈ S)
    (hS' : ∀ a ∈ S', ∀ b, b < a → b ∈ S') (x : Q) :
    rposCount S x 0 * rposCount S' x 1 ≤ rposCount (S ∪ S') x 1 * rposCount (S ∩ S') x 0 := by
  simp only [rposCount_eq_posCount_toDual, map_union, map_inter]
  refine posCount_cross ?_ ?_ (toDual x)
  · intro a ha b hab
    rw [mem_map_equiv] at ha ⊢
    exact hS _ ha _ hab
  · intro a ha b hab
    rw [mem_map_equiv] at ha ⊢
    exact hS' _ ha _ hab

end PosetSharedMiddle
