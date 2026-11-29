import WordFluxProof

namespace TripodClosurePure
open TripodTerminal

theorem small64 (n : Nat) (h : n<64) : n.toUInt64.toNat=n := by
  change (UInt64.ofNat n).toNat=n
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt]
  change n<18446744073709551616
  omega

theorem highLowBit (w : UInt16) {i : Nat} (hi : 16≤i) : w.toNat.testBit i=false := by
  have hw : w.toNat<2^16 := w.toNat_lt
  have h := Nat.testBit_mod_two_pow w.toNat 16 i
  rw [Nat.mod_eq_of_lt hw] at h
  simpa [show ¬i<16 by omega] using h

theorem shiftedBand (w : UInt16) (p q v : Nat)
    (hp : p<4) (hq : q<4) (hv : v<16) :
    has64 (w.toUInt64 <<< (16*p).toUInt64) (16*q+v).toUInt64 =
      (if p=q then has16 w v.toUInt64 else false) := by
  have h₁ : 16*p<64 := by omega
  have h₂ : 16*q+v<64 := by omega
  simp only [has64_nat, has16_nat, UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64,
    small64 _ h₁, small64 _ h₂, small64 _ (show v<64 by omega),
    Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt (show v<64 by omega)]
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp only [show 16*q+v<64 by omega,decide_true,Bool.true_and]
  by_cases he : p=q
  · subst q
    simp [show 16*p≤16*p+v by omega,show 16*p+v-16*p=v by omega]
  · by_cases h : p<q
    · have h₃ : 16≤16*q+v-16*p := by omega
      simp [he,show 16*p≤16*q+v by omega,highLowBit w h₃]
    · simp [he,show ¬16*p≤16*q+v by omega]

theorem contains_addRow (f : Flux) (p q v : Nat) (hp : p<16) (hq : q<16) (hv : v<16)
    (w : UInt16) :
    (addRow' f p w).contains (16*q+v) =
      (f.contains (16*q+v) || (if p=q then has16 w v.toUInt64 else false)) := by
  have h1 : (16*q+v<64) ↔ q<4 := by omega
  have h2 : (16*q+v<128) ↔ q<8 := by omega
  have h3 : (16*q+v<192) ↔ q<12 := by omega
  have idx : (16*q+v)%64 = 16*(q%4)+v := by omega
  have band (x : UInt64) (eq : p%4=q%4 ↔ p=q) :
      has64 (x ||| (w.toUInt64 <<< (16*(p%4)).toUInt64)) (16*(q%4)+v).toUInt64 =
        (has64 x (16*(q%4)+v).toUInt64 || (if p=q then has16 w v.toUInt64 else false)) := by
    rw [has64_or,shiftedBand w (p%4) (q%4) v (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) hv]
    simp only [eq]
  simp only [contains_def,wordAt,h1,h2,h3,idx,addRow']
  by_cases hp4 : p<4 <;> by_cases hq4 : q<4
  · have eq : p%4=q%4 ↔ p=q := by omega
    simpa only [hp4,hq4,if_pos] using band f.a eq
  · have eq : p≠q := by omega
    simp [hp4,hq4,eq]
  · have eq : p≠q := by omega
    by_cases hp8 : p<8 <;> by_cases hp12 : p<12 <;> simp [hp4,hq4,hp8,hp12,eq]
  · by_cases hp8 : p<8 <;> by_cases hq8 : q<8
    · have eq : p%4=q%4 ↔ p=q := by omega
      simpa only [hp4,hq4,hp8,hq8,if_pos,if_neg] using band f.b eq
    · have eq : p≠q := by omega
      by_cases hq12 : q<12 <;> simp [hp4,hq4,hp8,hq8,hq12,eq]
    · have eq : p≠q := by omega
      by_cases hp12 : p<12 <;> simp [hp4,hq4,hp8,hq8,hp12,eq]
    · by_cases hp12 : p<12 <;> by_cases hq12 : q<12
      · have eq : p%4=q%4 ↔ p=q := by omega
        simpa only [hp4,hq4,hp8,hq8,hp12,hq12,if_pos,if_neg] using band f.c eq
      · have eq : p≠q := by omega
        simp [hp4,hq4,hp8,hq8,hp12,hq12,eq]
      · have eq : p≠q := by omega
        simp [hp4,hq4,hp8,hq8,hp12,hq12,eq]
      · have eq : p%4=q%4 ↔ p=q := by omega
        simpa only [hp4,hq4,hp8,hq8,hp12,hq12,if_pos,if_neg] using band f.d eq

#print axioms shiftedBand
#print axioms contains_addRow
end TripodClosurePure
