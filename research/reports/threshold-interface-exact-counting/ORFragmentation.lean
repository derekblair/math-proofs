import Lean
namespace ORFragmentation
theorem or_flip (x y z : Bool) :
    ((x || y) != (x || z)) = (!x && (y != z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem omitted_pairs_charge (N f g : Nat)
    (hx:f≤N) (hy:g≤N) :
    N*(f+g) ≤ 2*(N*f+(N-f)*g) := by
  have h1 : f*g≤f*N := Nat.mul_le_mul_left f hy
  have h2 : f*g≤N*g := Nat.mul_le_mul_right g hx
  have h3 : N*g=(N-f)*g+f*g := by
    have w := Nat.sub_add_cancel hx
    have u := congrArg (fun z : Nat => z*g) w
    simpa only [Nat.add_mul] using u.symm
  rw [Nat.mul_comm f N] at h1
  rw [Nat.mul_add]
  omega

theorem residue_keeps_digit (x y u v M : Int)
    (hm : 0 < M) (hu : 0 ≤ u ∧ u < M) (hv : 0 ≤ v ∧ v < M)
    (hSame : M*x+u = M*y+v) : u=v := by
  by_cases hxy : x=y
  · simpa [hxy] using hSame
  · by_cases h : x<y
    · have s : M*(x+1) ≤ M*y := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add,Int.mul_one] at s
      omega
    · have s : M*(y+1) ≤ M*x := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add,Int.mul_one] at s
      omega

#print axioms or_flip
#print axioms omitted_pairs_charge
#print axioms residue_keeps_digit
end ORFragmentation
