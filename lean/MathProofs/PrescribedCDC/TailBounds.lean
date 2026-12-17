import MathProofs.PrescribedCDC.TailBits

/-!
# Comparing joined bounds with the bounds of a witness

Three planes hold a bound of the right operand in every slot. Adding the
bound of the left operand gives the thresholds of a sum, and two masks
in opposite positions give the joined bound. A slot without excess
respects every bound of the witness. Nothing here depends on the
certificate.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail

theorem testBit_bool_rec (x y : ℕ) (b : Bool) (s : ℕ) :
    (Bool.rec (motive := fun _ => ℕ) x y b).testBit s =
      Bool.rec (motive := fun _ => Bool) (x.testBit s) (y.testBit s) b := by
  cases b <;> rfl

/-- The bound stored in three planes at slot `s`. -/
def planeVal (lo mi hi s : ℕ) : ℕ :=
  (lo.testBit s).toNat + 2 * (mi.testBit s).toNat + 4 * (hi.testBit s).toNat

theorem planeVal_lt (lo mi hi s : ℕ) : planeVal lo mi hi s < 8 := by
  unfold planeVal
  cases lo.testBit s <;> cases mi.testBit s <;> cases hi.testBit s <;> decide

theorem atLeast_testBit {all lo mi hi k s : ℕ} (ha : all.testBit s = true) :
    (atLeast all lo mi hi k).testBit s = decide (k ≤ planeVal lo mi hi s) := by
  unfold atLeast planeVal
  simp only [testBit_bool_rec, land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or, ha, Nat.zero_testBit]
  generalize lo.testBit s = l
  generalize mi.testBit s = m
  generalize hi.testBit s = h
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> revert l m h <;> decide
  · have b (j : ℕ) (hj : j < 8) : Nat.ble k j = false := by
      rw [ble_eq']
      exact decide_eq_false (by omega)
    rw [b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), b 4 (by omega),
      b 5 (by omega), b 6 (by omega), b 7 (by omega)]
    symm
    apply decide_eq_false
    cases l <;> cases m <;> cases h <;> simp <;> omega

/-! ## Thresholds of a sum -/

def Five.get (f : Five) (k : ℕ) : ℕ := [f.t0, f.t1, f.t2, f.t3, f.t4].getD k 0

theorem fiveOf_get {all lo mi hi a s k : ℕ} (ha : all.testBit s = true) (hk : k < 5) :
    ((fiveOf all lo mi hi a).get k).testBit s = decide (k ≤ a + planeVal lo mi hi s) := by
  have e : ((fiveOf all lo mi hi a).get k) = atLeast all lo mi hi (k - a) := by
    interval_cases k <;> rfl
  rw [e, atLeast_testBit ha]
  exact decide_eq_decide.mpr (by omega)

theorem fives_cons (all lo mi hi : ℕ) (rest : List ℕ) (a : ℕ) :
    fives all (lo :: mi :: hi :: rest) a =
      fiveOf all lo mi hi (a % 8) :: fives all rest (a >>> 3) := by
  rw [fives]
  rfl

theorem fives_length (all : ℕ) : ∀ (planes : List ℕ) (a : ℕ),
    (fives all planes a).length = planes.length / 3
  | lo :: mi :: hi :: rest, a => by
    rw [fives_cons, List.length_cons, fives_length all rest, List.length_cons, List.length_cons,
      List.length_cons]
    omega
  | [], _ => by simp [fives]
  | [_], _ => by simp [fives]
  | [_, _], _ => by simp [fives]

theorem fives_get (all : ℕ) : ∀ (planes : List ℕ) (a m : ℕ), 3 * m + 2 < planes.length →
    (fives all planes a)[m]? = some (fiveOf all (planes.getD (3*m) 0) (planes.getD (3*m+1) 0)
      (planes.getD (3*m+2) 0) ((a >>> (3*m)) % 8))
  | lo :: mi :: hi :: rest, a, 0, _ => by
    rw [fives_cons]
    rfl
  | lo :: mi :: hi :: rest, a, m+1, h => by
    rw [fives_cons, List.getElem?_cons_succ, fives_get all rest (a >>> 3) m (by simp at h; omega)]
    rw [show 3 * (m+1) = 3 * m + 3 by ring, show 3 * m + 3 + 1 = 3 * m + 1 + 3 by ring,
      show 3 * m + 3 + 2 = 3 * m + 2 + 3 by ring]
    simp only [List.getD_cons_succ, ← Nat.shiftRight_add, Nat.add_comm 3 (3*m)]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | [_, _], _, _, h => by simp at h

/-! ## Joined bounds -/

theorem pick_quadOf (own opp : Five) {v : ℕ} (hv : v < 4) (p : ℕ) :
    (Quad.pick (quadOf own opp) v).testBit p =
      ((own.get (v+1)).testBit p && (opp.get v).testBit p) := by
  interval_cases v <;> exact Nat.testBit_and _ _ _

theorem top_quadOf (own opp : Five) (h : (quadOf own opp).top < 4) :
    Quad.pick (quadOf own opp) (quadOf own opp).top = 0 := by
  unfold quadOf quadTop at *
  simp only [bool_rec_eq, beq_eq'] at *
  split_ifs at * with h3 h2 h1 h0 <;> simp_all [Quad.pick] <;> rfl

theorem excess_cons (r : Quad) (qs : List Quad) (caps : ℕ) :
    excess (r :: qs) caps = Bool.rec (motive := fun _ => ℕ)
      (Nat.lor (Quad.pick r (caps % 8)) (excess qs (caps >>> 3)))
      (excess qs (caps >>> 3)) (Nat.ble r.top (caps % 8)) := rfl

theorem excessLit_eq (qs : List Quad) (caps : ℕ) : excessLit qs caps = excess qs caps := by
  cases caps <;> rfl

/-- Without excess at a slot, each mask either has no slot above the bound of
the witness, or this slot is not above it. -/
theorem excess_false {p : ℕ} : ∀ {qs : List Quad} {caps : ℕ},
    (excess qs caps).testBit p = false → ∀ {m : ℕ} {r : Quad}, qs[m]? = some r →
      r.top ≤ (caps >>> (3*m)) % 8 ∨ (Quad.pick r ((caps >>> (3*m)) % 8)).testBit p = false
  | [], _, _, _, _, hr => by simp at hr
  | r :: qs, caps, h, m, r', hr => by
    rw [excess_cons, testBit_bool_rec, ble_eq'] at h
    have rest : (excess qs (caps >>> 3)).testBit p = false := by
      by_cases hc : r.top ≤ caps % 8
      · rwa [decide_eq_true hc] at h
      · rw [decide_eq_false hc, lor_eq, Nat.testBit_or, Bool.or_eq_false_iff] at h
        exact h.2
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      by_cases hc : r.top ≤ caps % 8
      · exact .inl hc
      · rw [decide_eq_false hc, lor_eq, Nat.testBit_or, Bool.or_eq_false_iff] at h
        exact .inr h.1
    | succ m =>
      rw [List.getElem?_cons_succ] at hr
      have := excess_false rest hr
      rwa [← Nat.shiftRight_add, show 3 + 3 * m = 3 * (m+1) by ring] at this

/-- The joined bound of a slot without excess is at most the bound of the witness. -/
theorem joined_le {own opp : Five} {c p : ℕ} {A B : ℕ}
    (hown : ∀ k < 5, (own.get k).testBit p = decide (k ≤ A))
    (hopp : ∀ k < 5, (opp.get k).testBit p = decide (k ≤ B))
    (h : (quadOf own opp).top ≤ c ∨ (Quad.pick (quadOf own opp) c).testBit p = false) :
    min 4 (min A (1 + B)) ≤ c := by
  have bit : ∀ v < 4, (Quad.pick (quadOf own opp) v).testBit p = false → min 4 (min A (1 + B)) ≤ v := by
    intro v hv hb
    rw [pick_quadOf _ _ hv, hown _ (by omega), hopp _ (by omega), Bool.and_eq_false_iff] at hb
    rcases hb with hb | hb
    · have := of_decide_eq_false hb
      omega
    · have := of_decide_eq_false hb
      omega
  rcases h with h | h
  · by_cases ht : (quadOf own opp).top < 4
    · have z := top_quadOf own opp ht
      have := bit _ ht (by rw [z, Nat.zero_testBit])
      omega
    · omega
  · by_cases hc : c < 4
    · exact bit c hc h
    · omega

end MarkedTreeCut.FivePalette.Register.Tail
