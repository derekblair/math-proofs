import ClosureProofCompute
import Std.Tactic.BVDecide

namespace TripodClosurePure
open TripodTerminal

def has64 (x k : UInt64) : Bool := ((x >>> k) &&& 1) == 1
def has16 (x : UInt16) (k : UInt64) : Bool :=
  ((x.toUInt64 >>> k) &&& 1) == 1

theorem has64_nat (x k : UInt64) :
    has64 x k = x.toNat.testBit (k.toNat%64) := by
  apply Bool.eq_iff_iff.mpr
  unfold has64
  rw [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_and,UInt64.toNat_shiftRight]
  change ((x.toNat >>> (k.toNat%64)) &&& 1)=1 ↔ _
  rw [Nat.and_comm,Nat.one_and_eq_mod_two,Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight]
  simp

theorem has16_nat (x : UInt16) (k : UInt64) :
    has16 x k = x.toNat.testBit (k.toNat%64) := by
  change has64 x.toUInt64 k = _
  rw [has64_nat,UInt16.toNat_toUInt64]

theorem has64_or (x y k : UInt64) :
    has64 (x ||| y) k = (has64 x k || has64 y k) := by
  simp [has64_nat]

theorem has64_and (x y k : UInt64) :
    has64 (x &&& y) k = (has64 x k && has64 y k) := by
  simp [has64_nat]

theorem has64_zero (k : UInt64) : has64 0 k=false := by
  simp [has64_nat]

theorem has16_or (x y : UInt16) (k : UInt64) :
    has16 (x ||| y) k = (has16 x k || has16 y k) := by
  simp [has16_nat]

theorem has16_low_slice (x off k : UInt64) (ho : off≤48) (hk : k<16) :
    has16 (x >>> off).toUInt16 k = has64 x (off+k) := by
  have hno : off.toNat≤48 := UInt64.le_iff_toNat_le.mp ho
  have hnk : k.toNat<16 := UInt64.lt_iff_toNat_lt.mp hk
  have hk64 : k.toNat<64 := by omega
  have ho64 : off.toNat<64 := by omega
  have hs64 : off.toNat+k.toNat<64 := by omega
  have hadd : (off+k).toNat=off.toNat+k.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt]
    change off.toNat+k.toNat<18446744073709551616
    omega
  simp only [has16_nat,has64_nat,UInt64.toNat_toUInt16,UInt64.toNat_shiftRight,
    Nat.mod_eq_of_lt hk64,Nat.mod_eq_of_lt ho64,Nat.mod_eq_of_lt hs64,hadd]
  change (((x.toNat >>> off.toNat) % 2^16).testBit k.toNat) =
    x.toNat.testBit (off.toNat+k.toNat)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hnk]

theorem has16_one_shift (u : UInt16) (k : UInt64) (hu : u<16) (hk : k<16) :
    has16 (1 <<< u) k = (u.toUInt64 == k) := by
  have hnu : u.toNat<16 := UInt16.lt_iff_toNat_lt.mp hu
  have hnk : k.toNat<16 := UInt64.lt_iff_toNat_lt.mp hk
  have hk64 : k.toNat<64 := by omega
  simp only [has16_nat,UInt16.toNat_shiftLeft,Nat.mod_eq_of_lt hk64,Nat.mod_eq_of_lt hnu]
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,←UInt64.toNat_inj,UInt16.toNat_toUInt64]
  change (decide (k.toNat<16) &&
    (decide (u.toNat≤k.toNat) && (1:Nat).testBit (k.toNat-u.toNat))) = true ↔ _
  simp only [hnk,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

def wordAt (f : Flux) (i : Nat) : UInt64 :=
  if i<64 then f.a else if i<128 then f.b else if i<192 then f.c else f.d

theorem contains_def (f : Flux) (n : Nat) :
    f.contains n=has64 (wordAt f n) ((n%64).toUInt64) := rfl

theorem contains_orFlux (f g : Flux) (n : Nat) :
    (orFlux f g).contains n=(f.contains n || g.contains n) := by
  simp only [contains_def,wordAt,orFlux]
  split <;> rename_i h
  · simp only [has64_or]
  · split <;> rename_i h'
    · simp only [has64_or]
    · split <;> simp only [has64_or]

theorem contains_zero (n : Nat) : zero.contains n=false := by
  simp only [contains_def,wordAt,zero]
  split <;> try rw [has64_zero]
  split <;> try rw [has64_zero]
  split <;> rw [has64_zero]

theorem contains_row (f : Flux) (p v : Nat) (hp : p<16) (hv : v<16) :
    f.contains (16*p+v)=has16 (row f p) v.toUInt64 := by
  have h1 : (16*p+v<64) ↔ p<4 := by omega
  have h2 : (16*p+v<128) ↔ p<8 := by omega
  have h3 : (16*p+v<192) ↔ p<12 := by omega
  have idx : (16*p+v)%64 = 16*(p%4)+v := by omega
  have ho : (16*(p%4)).toUInt64≤(48:UInt64) := by
    have ht : 16*(p%4)≤48 := by omega
    rw [UInt64.le_iff_toNat_le]
    simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show 16*(p%4)<UInt64.size by
      have hsize : UInt64.size=18446744073709551616 := by decide
      omega)] using ht
  have hk : v.toUInt64<(16:UInt64) := by
    rw [UInt64.lt_iff_toNat_lt]
    simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v<UInt64.size by
      have hsize : UInt64.size=18446744073709551616 := by decide
      omega)] using hv
  have hsum : (16*(p%4)+v).toUInt64=(16*(p%4)).toUInt64+v.toUInt64 := by
    exact UInt64.ofNat_add _ _
  simp only [contains_def,wordAt,h1,h2,h3,idx,row]
  rw [hsum,has16_low_slice _ _ _ ho hk]

#print axioms has64_or
#print axioms has16_low_slice
#print axioms contains_orFlux
#print axioms contains_row
end TripodClosurePure
