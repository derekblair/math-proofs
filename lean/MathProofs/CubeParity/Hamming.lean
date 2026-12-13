import MathProofs.CubeParity.Moment

/-!
# The heavy-coordinate Hamming seed

The nonzero binary columns index all syndrome changes. The indicator of
the zero syndrome and its signed adjacency image have complementary
supports, giving a Boolean spin in each layer of the heavy coordinate.
-/

namespace CubeParity

variable {ι : Type} [DecidableEq ι]

private def spinSign (b : Bool) : ℤ := if b then -1 else 1

private theorem spinSign_sq (b : Bool) : spinSign b * spinSign b = 1 := by
  cases b <;> decide

private theorem spinSign_neg (b : Bool) : spinSign (!b) = -spinSign b := by
  cases b <;> decide

section Ordered

variable [Fintype ι]

private def orderedSign (e : ι ≃ Fin (Fintype.card ι)) (x : Vertex ι) (i : ι) : ℤ :=
  ∏ j, if e j < e i then spinSign (x j) else 1

private theorem orderedSign_flip (e : ι ≃ Fin (Fintype.card ι)) (x : Vertex ι) (i j : ι) :
    orderedSign e (flip i x) j = (if e i < e j then -1 else 1) * orderedSign e x j := by
  let d : ι → ℤ := fun k => if k = i then (if e i < e j then -1 else 1) else 1
  have hd : (if e i < e j then (-1 : ℤ) else 1) = ∏ k, d k := by simp [d]
  unfold orderedSign
  rw [hd, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k = i
  · subst k
    by_cases hlt : e i < e j <;> simp [d, hlt, spinSign_neg]
  · simp [d, h, flip_other h]

/-- Every finite cube has a fully frustrated signing. Each edge records
the parity of the set bits strictly preceding its direction. -/
theorem exists_fully (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ A : Signing ι, Fully A := by
  let e := Fintype.equivFin ι
  have hu (x : Vertex ι) (i : ι) : orderedSign e x i = 1 ∨ orderedSign e x i = -1 := by
    apply mul_self_eq_one_iff.mp
    unfold orderedSign
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    split
    · apply spinSign_sq
    · rfl
  have hs (x : Vertex ι) (i : ι) : orderedSign e (flip i x) i = orderedSign e x i := by
    simp [orderedSign_flip]
  refine ⟨⟨orderedSign e, hu, hs⟩, ?_⟩
  intro x i j hij
  change orderedSign e x i * orderedSign e (flip i x) j =
    -(orderedSign e x j * orderedSign e (flip j x) i)
  rw [orderedSign_flip, orderedSign_flip]
  rcases lt_or_gt_of_ne (e.injective.ne hij) with h | h <;>
    simp [h, not_lt_of_ge h.le, mul_comm]

end Ordered

section Layers

/-- Multiplying by a sign at each endpoint implements vertex switching. -/
private def bySpin (A : Signing ι) (s : Vertex ι → ℤ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) : Signing ι where
  edge x i := s x * (A.edge x i * s (flip i x))
  unit x i := by
    rcases A.unit x i with h | h <;> rcases hs x with hx | hx <;>
      rcases hs (flip i x) with hy | hy <;> norm_num [h, hx, hy]
  symm x i := by rw [flip_flip, A.symm]; ring

private theorem bySpin_fully {A : Signing ι} (hA : Fully A) (s : Vertex ι → ℤ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) : Fully (bySpin A s hs) := by
  have path (x : Vertex ι) (i j : ι) :
      (bySpin A s hs).edge x i * (bySpin A s hs).edge (flip i x) j =
        (s x * s (flip j (flip i x))) * (A.edge x i * A.edge (flip i x) j) := by
    dsimp only [bySpin]
    rcases hs (flip i x) with h | h <;> rw [h] <;> ring
  intro x i j hij
  rw [path, path, flip_comm j i, hA x i j hij, mul_neg]

private def tailBits (x : Vertex (Option ι)) : Vertex ι := fun i => x (some i)

private theorem tail_none (x : Vertex (Option ι)) :
    tailBits (flip none x) = tailBits x := by
  funext i
  exact flip_other (by simp : some i ≠ (none : Option ι)) x

private theorem tail_some (x : Vertex (Option ι)) (i : ι) :
    tailBits (flip (some i) x) = flip i (tailBits x) := by
  funext j
  simp [flip, tailBits]

private theorem head_some (x : Vertex (Option ι)) (i : ι) :
    flip (some i) x none = x none :=
  flip_other (by simp) x

/-- The two leaf layers have opposite edge signs. -/
private def firstAxis (A : Signing ι) : Signing (Option ι) where
  edge x
    | none => 1
    | some i => spinSign (x none) * A.edge (tailBits x) i
  unit x
    | none => .inl rfl
    | some i => by
      cases hx : x none <;> rcases A.unit (tailBits x) i with h | h <;> norm_num [spinSign, h]
  symm x
    | none => rfl
    | some i => by simp only [head_some, tail_some, A.symm]

private theorem firstAxis_fully {A : Signing ι} (hA : Fully A) : Fully (firstAxis A) := by
  intro x i j h
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (h rfl)
    | some j => simp [firstAxis, tail_none, spinSign_neg]
  | some i =>
    cases j with
    | none => simp [firstAxis, tail_none, spinSign_neg]
    | some j =>
      have hij : i ≠ j := by simpa using h
      cases hx : x none <;>
        simpa [firstAxis, head_some, tail_some, hx, spinSign] using hA (tailBits x) i j hij

end Layers

section Code

private abbrev Words (k : ℕ) := Fin (k + 1) → Fin 2

private theorem word_double {k : ℕ} (z : Words k) : z + z = 0 := by
  funext i
  exact (by decide : ∀ b : Fin 2, b + b = 0) (z i)

private theorem word_count (k : ℕ) :
    Fintype.card {z : Words k // z ≠ 0} = 2 * 2 ^ k - 1 := by
  rw [Fintype.card_subtype_compl (fun z : Words k => z = 0), Fintype.card_subtype_eq]
  simp [Words, pow_succ, mul_comm]

variable [Fintype ι]

/-- The signed adjacency image of the Hamming indicator vanishes on
the code and is a sign everywhere else. -/
private theorem code_pair {k : ℕ} (c : ι ≃ {z : Words k // z ≠ 0}) (A : Signing ι) :
    ∃ η : Vertex ι → ℤ, ∀ x, (η x = 1 ∧ adj A η x = 0) ∨
      (η x = 0 ∧ (adj A η x = 1 ∨ adj A η x = -1)) := by
  let col : ι → Words k := fun i => (c i).val
  let syn (x : Vertex ι) : Words k := ∑ j, if x j then col j else 0
  let η (x : Vertex ι) : ℤ := if syn x = 0 then 1 else 0
  have update (x : Vertex ι) (i : ι) : syn (flip i x) = syn x + col i := by
    calc
      _ = ∑ j, ((if x j then col j else 0) + if j = i then col i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          cases hx : x i <;> simp [hx, word_double]
        · simp [h, flip_other h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [syn]
  have test (x : Vertex ι) (i : ι) : η (flip i x) = if syn x = col i then 1 else 0 := by
    have he : syn (flip i x) = 0 ↔ syn x = col i := by
      rw [update]
      exact ⟨fun h => add_right_cancel (h.trans (word_double (col i)).symm),
        fun h => by rw [h, word_double]⟩
    simp only [η, he]
  refine ⟨η, fun x => ?_⟩
  by_cases hx : syn x = 0
  · left
    refine ⟨by simp [η, hx], Finset.sum_eq_zero fun i _ => ?_⟩
    have hn : syn x ≠ col i := hx ▸ (c i).property.symm
    simp [test, hn]
  · right
    refine ⟨by simp [η, hx], ?_⟩
    obtain ⟨i, hi⟩ := c.surjective ⟨syn x, hx⟩
    have unique (j : ι) : syn x = col j ↔ i = j := by
      have hi' : col i = syn x := congrArg Subtype.val hi
      rw [← hi']
      exact ⟨fun h => c.injective (Subtype.ext h), fun h => congrArg col h⟩
    have e : adj A η x = A.edge x i := by
      unfold adj
      simp_rw [test, unique]
      simp
    rw [e]
    exact A.unit x i

private def heavySpin (A : Signing ι) (η : Vertex ι → ℤ) (x : Vertex (Option ι)) : ℤ :=
  adj A η (tailBits x) + spinSign (x none) * η (tailBits x)

private theorem heavySpin_field {A : Signing ι} (hA : Fully A)
    (η : Vertex ι → ℤ) (R : ℤ) (hc : (Fintype.card ι : ℤ) = 2 * R - 1)
    (x : Vertex (Option ι)) :
    (R - 1) * heavySpin A η (flip none x) +
      (∑ i, (firstAxis A).edge x (some i) * heavySpin A η (flip (some i) x)) =
      R * heavySpin A η x := by
  have leaf (i : ι) :
      (firstAxis A).edge x (some i) * heavySpin A η (flip (some i) x) =
      spinSign (x none) * (A.edge (tailBits x) i * adj A η (flip i (tailBits x))) +
        A.edge (tailBits x) i * η (flip i (tailBits x)) := by
    simp only [firstAxis, heavySpin, head_some, tail_some]
    cases hx : x none <;> simp [spinSign] <;> ring
  have leaves : (∑ i, (firstAxis A).edge x (some i) * heavySpin A η (flip (some i) x)) =
      spinSign (x none) * adj A (adj A η) (tailBits x) + adj A η (tailBits x) := by
    simp_rw [leaf, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [leaves, hA.adj_sq, hc]
  simp only [heavySpin, tail_none, flip_same, spinSign_neg]
  ring

end Code

/-- With weight `2^k-1` on the first axis and unit weights on the
`2 * 2^k - 1` remaining axes, every vertex has weighted degree `2^k`. -/
theorem hamming_seed (k : ℕ) :
    ∃ A : Signing (Option (Fin (2 * 2^k - 1))), Fully A ∧
      ∀ x, (((2^k - 1 : ℕ) : ℤ) * A.edge x none + ∑ i, A.edge x (some i)) = ((2^k : ℕ) : ℤ) := by
  let I := Fin (2 * 2^k - 1)
  let c : I ≃ {z : Words k // z ≠ 0} := Fintype.equivOfCardEq
    ((Fintype.card_fin _).trans (word_count k).symm)
  obtain ⟨A, hA⟩ := exists_fully I
  obtain ⟨η, hη⟩ := code_pair c A
  let s := heavySpin A η
  have hs (x : Vertex (Option I)) : s x = 1 ∨ s x = -1 := by
    rcases hη (tailBits x) with ⟨he, hg⟩ | ⟨he, hg⟩
    · simpa [s, heavySpin, he, hg] using mul_self_eq_one_iff.mp (spinSign_sq (x none))
    · simpa [s, heavySpin, he] using hg
  let B := bySpin (firstAxis A) s hs
  refine ⟨B, bySpin_fully (firstAxis_fully hA) s hs, fun x => ?_⟩
  have hp : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by decide)
  have hc : (Fintype.card I : ℤ) = 2 * ((2^k : ℕ) : ℤ) - 1 := by
    rw [show Fintype.card I = 2 * 2^k - 1 from Fintype.card_fin _]
    omega
  rw [Nat.cast_sub hp, Nat.cast_one]
  calc
    _ = s x * ((((2^k : ℕ) : ℤ) - 1) * s (flip none x) +
        ∑ i, (firstAxis A).edge x (some i) * s (flip (some i) x)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      change _ * (s x * (1 * s (flip none x))) = _
      ring
    _ = s x * (((2^k : ℕ) : ℤ) * s x) := congrArg (s x * ·) (heavySpin_field hA η _ hc x)
    _ = _ := by rcases hs x with h | h <;> rw [h] <;> ring

end CubeParity
