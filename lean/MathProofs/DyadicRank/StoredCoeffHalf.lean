import MathProofs.DyadicRank.WordField

/-! The scale on the output side is fixed. To divide by two, add
the modulus on an odd word and discard the low bit. Keep the carry
until after the shift. The charge counts ripple-adder columns. -/
noncomputable section
namespace DyadicRank.StoredCoeff
variable {b q : ℕ} [Fact q.Prime]

def halve (b q : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let r := Bits.adc (b+1) x.1 (if x.1 % 2 = 0 then 0 else q) 0
  (r.1 / 2,x.2 + r.2)

theorem odd_spec (ho : (16 : ZMod q) ≠ 0) : q % 2 = 1 ∧ (2 : ZMod q) ≠ 0 := by
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    apply ho
    rw [show (16 : ZMod q) = 2^4 by norm_num,h]
    norm_num
  refine ⟨?_,hn⟩
  by_contra he
  have hd : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hq : 2 = q := ((Nat.dvd_prime (Fact.out : q.Prime)).mp hd).resolve_left (by decide)
  apply hn
  have h : ((2 : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    simp [hq]
  simpa using h

theorem halve_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (v : ZMod q) (c : ℕ) :
    halve b q (v.val,c) = ((v/2).val,c+(b+1)) := by
  obtain ⟨hr,hn⟩ := odd_spec ho
  let d := if v.val % 2 = 0 then 0 else q
  have hv := v.val_lt
  have hd : d = 0 ∨ d = q := by unfold d; split <;> simp
  have hc : (d : ZMod q) = 0 := by
    rcases hd with h | h <;> simp [h]
  have he : (v.val+d)/2*2 = v.val+d := by unfold d; split <;> omega
  have hl : (v.val+d)/2 < q := by omega
  have hs : (((v.val+d)/2 : ℕ) : ZMod q) = v/2 := by
    apply (eq_div_iff hn).mpr
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,hc,add_zero,ZMod.natCast_zmod_val]
      using congrArg (fun x : ℕ => (x : ZMod q)) he
  have hw : 2^(b+1) = 2^b * 2 := pow_succ _ _
  have ha := Bits.adc_spec (b+1) v.val d 0 (by omega) (by omega) (by decide)
  change ((Bits.adc (b+1) v.val d 0).1 / 2,c+(Bits.adc (b+1) v.val d 0).2) = _
  rewrite [ha,← hs,ZMod.val_natCast,Nat.mod_eq_of_lt hl]
  rfl

def scaled (b q : ℕ) (z : ℤ) :=
  halve b q (halve b q (halve b q (halve b q (Bits.reduce b q 5 z))))

theorem scaled_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (z : ℤ) (hz : z.natAbs < 2^5) :
    scaled b q z = (((z : ZMod q)/16).val,24*(b+1)) := by
  have he : (z : ZMod q)/2/2/2/2 = (z : ZMod q)/16 := by
    rw [show (16 : ZMod q) = 2^4 by norm_num]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  simp only [scaled,Bits.reduce_spec b hq 5 z hz,halve_spec hq ho,he]
  congr 1
  ring

end DyadicRank.StoredCoeff
