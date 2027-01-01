import HasseBankReady

/-! For an integer system the factorial counts summands in an absolute
value bound. It need not multiply the bit cost of the entire row. -/
namespace HasseCounting.Stack.SampleSweep
open CoMoMActualStep CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMRecursiveGeneric
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def detBits (u : ℕ) := u*u + 6*u^2*u

theorem integer_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {u : ℕ} (size : Fintype.card ι ≤ u)
    (entries : ∀ i j, |A i j| ≤ (2:ℤ)^(6*u^2)) :
    |A.det| ≤ (2:ℤ)^detBits u := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := (2:ℤ)^(6*u^2)) entries
  simp only [nsmul_eq_mul,AbsoluteValue.abs_apply] at h
  have fac : (Fintype.card ι).factorial ≤ (2^u)^u :=
    (Nat.factorial_le size).trans ((Nat.factorial_le_pow u).trans
      (Nat.pow_le_pow_left u.lt_two_pow_self.le _))
  have powers : (2^(6*u^2) : ℕ)^Fintype.card ι ≤ (2^(6*u^2) : ℕ)^u :=
    Nat.pow_le_pow_right (by positivity) size
  refine h.trans ?_
  rw [detBits,pow_add,pow_mul (2:ℤ) u u,pow_mul (2:ℤ) (6*u^2) u]
  exact_mod_cast Nat.mul_le_mul fac powers

structure SampleWidth (R B n w u : ℕ) : Prop where
  large : 4 ≤ u
  dimensions : R+B ≤ u
  order : HasseCounting.width R B ≤ u
  entry : entrySize R B n ≤ u
  room : bitBudget R B n + n + detBits u ≤ w

theorem sampleWidth_ok (h n : ℕ) :
    SampleWidth (types (2*h)) (4*h+2) n (Reader.pairWidth h n - 1)
      (Reader.scale h * (n+1)) := by
  let R := types (2*h)
  let B := 4*h+2
  let u := Reader.scale h * (n+1)
  have scale : Reader.scale h ≤ u := Nat.le_mul_of_pos_right _ (by omega)
  have count : Reader.countFactor h ≤ u := le_trans (by unfold Reader.scale; omega) scale
  have be : bitFactor R B ≤ Reader.scale h := Nat.le_add_left _ _
  have ex : B+(R+B) ≤ 2^4*(2*h+1)^2 := by unfold R B types; nlinarith
  have four : 4 ≤ B+(R+B) := by unfold B; omega
  have dims : B+(R+B) ≤ u := by
    refine ex.trans (le_trans Nat.lt_two_pow_self.le count)
  have sz : HasseCounting.width R B ≤ u := by
    unfold HasseCounting.width
    refine (Nat.mul_le_mul_right _ B.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) ex).trans count
  have small : entrySize R B n ≤ entryFactor R B*(n+1) := by
    unfold entrySize entryFactor
    rw [Nat.add_mul,Nat.one_mul]
    refine Nat.add_le_add (by omega) ?_
    rw [Nat.mul_right_comm (gridFactor R B)]
    exact Nat.mul_le_mul_right _ (grid_bound le_rfl le_rfl _)
  have hr : 1 ≤ R := by
    have e : 1 ≤ (2*h+1)*(2*h+1) := by exact Nat.mul_pos (by omega) (by omega)
    unfold R types
    omega
  have coeff : entryFactor R B ≤ bitFactor R B := by
    have a := Nat.le_mul_of_pos_left (entryFactor R B) hr
    have b := Nat.le_mul_of_pos_right (1+R*entryFactor R B) (show 0 < B+R+1+R by omega)
    unfold bitFactor
    omega
  have hb : bitBudget R B n ≤ u^2 := by
    unfold u
    rw [mul_pow]
    exact (bit_budget _ _ _).trans (Nat.mul_le_mul_right _
      (be.trans (Nat.le_self_pow (by decide) _)))
  have hn : n+1 ≤ u := Nat.le_mul_of_pos_left _ (by unfold Reader.scale; omega)
  have hu : 4 ≤ u := four.trans dims
  refine ⟨hu,by change R+B ≤ u; omega,sz,
    small.trans (Nat.mul_le_mul_right _ (coeff.trans be)),?_⟩
  change bitBudget R B n + n + detBits u ≤ 8*u^3-1
  have a : u ≤ u^2 := Nat.le_self_pow (by decide) _
  have b : 4*u^2 ≤ u^3 := by rw [pow_succ u 2,mul_comm 4]; gcongr
  have fit : bitBudget R B n + n + detBits u + 1 ≤ 8*u^3 := by
    unfold detBits
    nlinarith
  omega

variable {M r R B n w u : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ}

/-- A bound for the actual integer divisor matrix in any reachable frame. -/
theorem SampleWidth.det (room : SampleWidth R B n w u) (h : Ready R B n (r+1) D m p)
    (hk : Fintype.card (Fin M) ≤ B) (d : Fin M → Alphabet r → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j) :
    let row := squareIndexEquiv (Alphabet r) (Fin M)
    let A : Matrix _ _ ℤ := Matrix.of fun l j => FrameSolve.entry d m j (row l)
    |A.det| ≤ (2:ℤ)^detBits u := by
  intro row A
  have hj : Fintype.card (Alphabet r) ≤ R := (cardAlphabet r).le.trans (Nat.le_of_succ_le h.dim)
  have order : Fintype.card (Unknown (Alphabet r) (Fin M)) ≤ HasseCounting.width R B := by
    rw [Fintype.card_prod,offsetLE_card]
    exact Nat.mul_le_mul hk ((Nat.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hj hk)))
  have he (k j) : Fraction (inactiveD (I := Alphabet r) D k j) u := by
    obtain ⟨a,ha,eq⟩ := h.entries k (Sum.inl j)
    change D k (.inl j) = (a:ℚ) at eq
    change Fraction (D k (.inl j)) u
    rw [eq]
    exact Fraction.nat ((ha.trans room.entry).trans u.lt_two_pow_self.le)
  have hm (k) : Fraction (m k : ℚ) u := by
    have a := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have b := h.copies
    have c := room.dimensions
    exact Fraction.nat (le_trans (show m k ≤ u by omega) u.lt_two_pow_self.le)
  have rowBits : rowBudget (R+B) u ≤ 6*u^2 := by
    have size := room.dimensions
    have big := room.large
    calc
      _ ≤ rowBudget u u := by unfold rowBudget; gcongr
      _ ≤ _ := by unfold rowBudget; nlinarith
  apply integer_det_bound A (order.trans room.order)
  intro i j
  apply FrameSolve.integer_bound
  have f := system_size (hj.trans (Nat.le_add_right _ B)) (hk.trans (Nat.le_add_left _ R))
    he hm i j
  have eq : (A i j : ℚ) =
      squareSystemMatrix (inactiveD (I := Alphabet r) D) (fun k => (m k : ℚ)) i j :=
    FrameSolve.entry_eq _ d m hd j (row i)
  rw [eq]
  exact f.mono rowBits

end HasseCounting.Stack.SampleSweep
