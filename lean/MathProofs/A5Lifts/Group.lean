import MathProofs.A5Lifts.Tables

/-! # A verified numbering of the alternating group on five letters -/

namespace A5Lifts

abbrev A := alternatingGroup (Fin 5)

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && every n f

theorem every_iff {n : ℕ} {f : ℕ → Bool} :
    every n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h, g⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (g i) (fun e => e ▸ h),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

def mul (x y : ℕ) : ℕ := (products >>> (6 * (60 * x + y))) % 64

def rev (x : ℕ) : ℕ := (inverses >>> (6 * x)) % 64

private def entry (t i j : ℕ) : ℕ := ((t >>> (3 * (5 * i + j))) % 8) % 5

private def img (i j : ℕ) : ℕ := entry roots i (entry roots i j)

private theorem inv_ok : (every 60 fun i => every 5 fun j =>
    (entry roots i (entry backs i j) == j) && (entry backs i (entry roots i j) == j)) = true := by
  decide +kernel

private def root (i : Fin 60) : Equiv.Perm (Fin 5) where
  toFun j := ⟨entry roots i j, Nat.mod_lt _ (by decide)⟩
  invFun j := ⟨entry backs i j, Nat.mod_lt _ (by decide)⟩
  left_inv j := Fin.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (every_iff.mp (every_iff.mp inv_ok i i.isLt) j j.isLt)).2)
  right_inv j := Fin.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (every_iff.mp (every_iff.mp inv_ok i i.isLt) j j.isLt)).1)

/-- The permutation at an index is the square of its supplied square root in S₅. -/
def elem (i : ℕ) : A :=
  let g := root ⟨i % 60, Nat.mod_lt _ (by decide)⟩
  ⟨g * g, Equiv.Perm.mem_alternatingGroup.mpr (by rw [map_mul, Int.units_mul_self])⟩

private theorem elem_apply {i : ℕ} (hi : i < 60) (j : Fin 5) :
    ((elem i).val j).val = img i j := by
  change img (i % 60) j = _
  rw [Nat.mod_eq_of_lt hi]

@[simp] theorem elem_zero : elem 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  apply Fin.ext
  rw [elem_apply (by decide : 0 < 60)]
  exact beq_iff_eq.mp ((every_iff (f := fun k => img 0 k == k)).mp
    (by decide +kernel : every 5 (fun k => img 0 k == k) = true) j j.isLt)

private theorem apart : (every 60 fun i => every 60 fun j =>
    (i == j) || !(every 5 fun k => img i k == img j k)) = true := by
  decide +kernel

theorem elem_inj {i j : ℕ} (hi : i < 60) (hj : j < 60) (e : elem i = elem j) : i = j := by
  have h := every_iff.mp (every_iff.mp apart i hi) j hj
  have eq : (every 5 fun k => img i k == img j k) = true := by
    apply every_iff.mpr
    intro k hk
    apply beq_iff_eq.mpr
    exact (elem_apply hi ⟨k,hk⟩).symm.trans (e ▸ elem_apply hj ⟨k,hk⟩)
  simpa [eq] using h

theorem card_A : Fintype.card A = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

theorem elem_surjective (a : A) : ∃ i < 60, elem i = a := by
  have hi : Function.Injective (fun i : Fin 60 => elem i) :=
    fun i j e => Fin.ext (elem_inj i.isLt j.isLt e)
  obtain ⟨i, rfl⟩ := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, by rw [Fintype.card_fin, card_A]⟩ |>.2 <| a
  exact ⟨i, i.isLt, rfl⟩

private theorem mul_ok : (every 60 fun i => every 60 fun j =>
    (mul i j < 60) && every 5 fun k => img (mul i j) k == img i (img j k)) = true := by
  decide +kernel

theorem mul_lt {i j : ℕ} (hi : i < 60) (hj : j < 60) : mul i j < 60 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (every_iff.mp (every_iff.mp mul_ok i hi) j hj)).1

theorem elem_mul {i j : ℕ} (hi : i < 60) (hj : j < 60) :
    elem (mul i j) = elem i * elem j := by
  apply Subtype.ext
  apply Equiv.ext
  intro k
  apply Fin.ext
  change ((elem (mul i j)).val k).val = ((elem i).val ((elem j).val k)).val
  rw [elem_apply (mul_lt hi hj), elem_apply hi, elem_apply hj]
  exact beq_iff_eq.mp (every_iff.mp
    (Bool.and_eq_true_iff.mp (every_iff.mp (every_iff.mp mul_ok i hi) j hj)).2 k k.isLt)

private theorem rev_ok :
    (every 60 fun i => (rev i < 60) && (mul (rev i) i == 0)) = true := by decide +kernel

theorem rev_lt {i : ℕ} (hi : i < 60) : rev i < 60 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (every_iff.mp rev_ok i hi)).1

theorem elem_rev {i : ℕ} (hi : i < 60) : elem (rev i) = (elem i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← elem_mul (rev_lt hi) hi,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (every_iff.mp rev_ok i hi)).2, elem_zero]

end A5Lifts
