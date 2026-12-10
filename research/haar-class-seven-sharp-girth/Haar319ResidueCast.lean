import Haar319ConcretePorts

namespace Haar319Matrix

theorem add_residue_cast (x y w : Nat) :
    (((x+y*w%251)%251 : Nat) : F251) = (x : F251) + (y : F251)*(w : F251) := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]

theorem sub_residue_cast (x y w : Nat) :
    (((x+251-y*w%251)%251 : Nat) : F251) = (x : F251) - (y : F251)*(w : F251) := by
  have hlt : y*w%251 < 251 := Nat.mod_lt _ (by decide)
  have h : y*w%251 ≤ x+251 := by omega
  rw [ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, Nat.cast_mul]

theorem residue_eq_val {a : Nat} {z : F251} (ha : a < 251) (he : (a : F251) = z) :
    a = z.val := by
  rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

#print axioms add_residue_cast
#print axioms sub_residue_cast
#print axioms residue_eq_val
end Haar319Matrix
