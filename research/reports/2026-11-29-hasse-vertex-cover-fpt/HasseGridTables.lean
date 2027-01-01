import HasseGridFilter
import HasseExecutableCount

/-! The tables of the grid filter for a core order. For a core of length `h` the
zero-one matrix and the power matrix of `Exec.fixed` have explicit integer entries
in the slot and the type number, and these depend on `h` alone. Their entry bounds
give a width condition in `h` and the number `n` of labels. Under it, the bits that
the grid filter pushes on these tables are the grid of `Exec.fixed`. -/
namespace HasseCounting.Stack.Grid
open CoMoMRecursiveEvaluator CoMoMGenericMinors

/-- The entry of the zero-one matrix for a core of length `h` in slot `q` and type
number `p`. The core type `p < h` fits slot `2(p+1)`. The outsider type with
endpoints `a` and `b`, numbered `h+b+(h+1)a`, fits the odd slots `q` with `a ≤ q/2`
and `b ≤ h-q/2`. -/
def acceptZ (h q p : ℕ) : ℤ :=
  if p < h then (if q = 2*(p+1) then 1 else 0)
  else if q % 2 = 1 ∧ (p-h)/(h+1) ≤ q/2 ∧ (p-h)%(h+1) ≤ h-q/2 then 1 else 0

/-- The entry of the power matrix in slot `q` and type number `p`. -/
def powerZ (q p : ℕ) : ℤ := ((q+1)^(p+1) : ℕ)

theorem acceptZ_abs (h q p : ℕ) : |acceptZ h q p| ≤ 1 := by
  unfold acceptZ
  split_ifs <;> simp

theorem powerZ_abs {M c q p : ℕ} (hq : q < M) (hp : p < c) : |powerZ q p| ≤ ((M^c : ℕ) : ℤ) := by
  unfold powerZ
  rw [abs_of_nonneg (by positivity)]
  have h1 : (q+1)^(p+1) ≤ M^(p+1) := Nat.pow_le_pow_left hq _
  have h2 : M^(p+1) ≤ M^c := Nat.pow_le_pow_right (by omega) hp
  exact_mod_cast h1.trans h2

theorem types_succ (h : ℕ) : types h = (types h - 1) + 1 := by
  unfold types
  have : 0 < (h+1)*(h+1) := by positivity
  omega

/-- `maskBits_eq` for an alphabet size given as a successor by an equation. -/
theorem maskBits_eq' {κ : Type} [Fintype κ] [DecidableEq κ] {M W n ED EB : ℕ} (r c : ℕ)
    (hr : r = c+1) (nk : κ ≃ Fin M) (Dz Bz : ℕ → ℕ → ℤ) (D B : κ → Alphabet r → ℚ)
    (hD : ∀ k a, D k a = Dz (nk k) (Exec.number r a))
    (hB : ∀ k a, B k a = Bz (nk k) (Exec.number r a))
    (hDz : ∀ q < M, ∀ p < c, |Dz q p| ≤ ED) (hBz : ∀ q < M, ∀ p < c, |Bz q p| ≤ EB)
    (hE : 1 ≤ ED + gridSize r M n * EB)
    (hW : r.factorial * (ED + gridSize r M n * EB)^r < 2^W) :
    maskBits W Dz Bz c M (gridSize r M n) =
      ((List.range (gridSize r M n)).map fun j : ℕ =>
        decide (((j : ℚ)+1) ∈ Exec.grid D B n)).reverse := by
  subst hr
  exact maskBits_eq nk Dz Bz D B hD hB hDz hBz hE hW

variable {V : Type}

theorem accepts_number (c : List V) (i : Slot c) (x : Index c.length) :
    (if accepts c i x then (1:ℤ) else 0) =
      acceptZ c.length i.val (Exec.number _ (Exec.code c.length x)) := by
  rw [Exec.code_rank]
  rcases x with t | ⟨a,b⟩
  · simp [accepts,acceptZ,t.isLt]
  · have hb := b.isLt
    have e1 : (b.val + (c.length+1)*a.val)/(c.length+1) = a.val := by
      rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hb,Nat.zero_add]
    have e2 : (b.val + (c.length+1)*a.val)%(c.length+1) = b.val := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    simp [accepts,acceptZ,finProdFinEquiv_apply_val,e1,e2]

theorem matrix_accept (c : List V) (k : Slot c) (a : Alphabet (types c.length)) :
    HasseCounting.matrix (Exec.accept c) k a = (acceptZ c.length k.val (Exec.number _ a) : ℚ) := by
  obtain ⟨x,rfl⟩ := (Exec.code c.length).surjective a
  rw [← accepts_number c k x]
  simp only [HasseCounting.matrix,GapWordCoefficients.row,Exec.accept,Equiv.symm_apply_apply]
  split_ifs <;> simp_all

theorem integer_power (c : List V) (k : Slot c) (a : Alphabet (types c.length)) :
    integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)) k a =
      (powerZ k.val (Exec.number _ a) : ℚ) := by
  simp [integerMatrix,powerZ,Exec.exponent]

variable [Fintype V]

/-- For a core order `c` of length `h`, run the grid filter on the tables of `acceptZ h`
and `powerZ` with `M = 2h+2` slots, the `types h - 1` inactive type columns and the grid
size of `Exec.fixed`. At a width `W` that satisfies the condition below, its bits are
the membership bits of the grid that `Exec.fixed c` interpolates on. -/
theorem fixed_grid (c : List V) {W : ℕ}
    (hW : (types c.length).factorial *
      (1 + gridSize (types c.length) (2*c.length+2) (Fintype.card V) *
        (2*c.length+2)^(types c.length - 1))^(types c.length) < 2^W) :
    maskBits W (acceptZ c.length) powerZ (types c.length - 1) (2*c.length+2)
        (gridSize (types c.length) (2*c.length+2) (Fintype.card V)) =
      ((List.range (gridSize (types c.length) (2*c.length+2) (Fintype.card V))).map
        fun j : ℕ => decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
          (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
          (Fintype.card V))).reverse :=
  maskBits_eq' (ED := 1) (EB := (2*c.length+2)^(types c.length - 1))
    (types c.length) (types c.length - 1) (types_succ _)
    (Equiv.refl (Fin (2*c.length+2))) (acceptZ c.length) powerZ _ _
    (fun k a => matrix_accept c k a) (fun k a => integer_power c k a)
    (fun q _ p _ => (acceptZ_abs _ q p).trans_eq Nat.cast_one.symm)
    (fun q hq p hp => powerZ_abs hq hp) (by omega) hW

end HasseCounting.Stack.Grid
