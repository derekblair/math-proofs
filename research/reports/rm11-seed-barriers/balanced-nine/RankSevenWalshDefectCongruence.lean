import Lean

namespace BalancedNine.WalshDefect

/-- Nested pairs denote integer vectors of length two to the power n. -/
abbrev Vec : Nat → Type
  | 0 => Int
  | n+1 => Vec n × Vec n

def map2 (f : Int → Int → Int) : (n : Nat) → Vec n → Vec n → Vec n
  | 0, a, b => f a b
  | n+1, a, b => (map2 f n a.1 b.1, map2 f n a.2 b.2)

def energy : (n : Nat) → Vec n → Int
  | 0, x => x*x
  | n+1, x => energy n x.1 + energy n x.2

def transform : (n : Nat) → Vec n → Vec n
  | 0, x => x
  | n+1, x =>
      let a := transform n x.1
      let b := transform n x.2
      (map2 (· + ·) n a b, map2 (· - ·) n a b)

def twoPow : Nat → Int
  | 0 => 1
  | n+1 => 2 * twoPow n

theorem IntPairEnergy (a b : Int) :
    (a+b)*(a+b)+(a-b)*(a-b)=2*(a*a+b*b) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

theorem butterfly_energy (n : Nat) (a b : Vec n) :
    energy n (map2 (· + ·) n a b) + energy n (map2 (· - ·) n a b) =
      2 * (energy n a + energy n b) := by
  induction n with
  | zero => exact IntPairEnergy a b
  | succ n ih =>
    change
      (energy n (map2 (· + ·) n a.1 b.1) + energy n (map2 (· + ·) n a.2 b.2)) +
        (energy n (map2 (· - ·) n a.1 b.1) + energy n (map2 (· - ·) n a.2 b.2)) =
      2 * ((energy n a.1 + energy n a.2) + (energy n b.1 + energy n b.2))
    have h₁ := ih a.1 b.1
    have h₂ := ih a.2 b.2
    omega

/-- Parseval for the unnormalized Walsh transform, at every dimension. -/
theorem transform_energy (n : Nat) (x : Vec n) :
    energy n (transform n x) = twoPow n * energy n x := by
  induction n with
  | zero =>
    change energy 0 x = (1 : Int) * energy 0 x
    omega
  | succ n ih =>
    change energy n (map2 (· + ·) n (transform n x.1) (transform n x.2)) +
      energy n (map2 (· - ·) n (transform n x.1) (transform n x.2)) =
      (2 * twoPow n) * (energy n x.1 + energy n x.2)
    rw [butterfly_energy, ih x.1, ih x.2]
    simp only [Int.mul_add, Int.mul_assoc]

/-- Count coordinates nonzero modulo three. -/
def support3 : (n : Nat) → Vec n → Int
  | 0, x => if x % 3 = 0 then 0 else 1
  | n+1, x => support3 n x.1 + support3 n x.2

theorem square_eq_nonzero_mod3 (x : Int) :
    (x*x) % 3 = (if x % 3 = 0 then 0 else 1) := by
  rw [Int.mul_emod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h]

theorem energy_mod3 (n : Nat) (x : Vec n) :
    (energy n x) % 3 = (support3 n x) % 3 := by
  induction n with
  | zero =>
    change (x*x)%3 = (if x%3=0 then 0 else 1)%3
    rw [square_eq_nonzero_mod3]
    split <;> decide
  | succ n ih =>
    change (energy n x.1 + energy n x.2)%3 =
      (support3 n x.1 + support3 n x.2)%3
    rw [Int.add_emod, ih x.1, ih x.2, ← Int.add_emod]

/-- Modular support relation for a thirty-two-point Walsh channel. -/
theorem Walsh32(support : Vec 5) :
    support3 5 (transform 5 support) % 3 = (2 * support3 5 support) % 3 := by
  rw [← energy_mod3, transform_energy]
  change (32 * energy 5 support)%3 = (2 * support3 5 support)%3
  rw [Int.mul_emod, Int.mul_emod 2, energy_mod3]
  rfl

/-- A missing target costs two, an extra costs one. -/
theorem defect_congruence (observed target missing extra : Int)
    (h : observed = target - missing + extra) :
    (2 * missing + extra) % 3 = (observed - target) % 3 := by omega

#print axioms IntPairEnergy
#print axioms butterfly_energy
#print axioms transform_energy
#print axioms Walsh32
#print axioms defect_congruence


/-- Combine the Walsh support calculation with the omission/extra budget. -/
theorem Walsh32_defect (spatial : Vec 5) (target missing extra : Int)
    (h : support3 5 (transform 5 spatial) = target - missing + extra) :
    (2 * missing + extra) % 3 = (2 * support3 5 spatial - target) % 3 := by
  rw [defect_congruence _ target missing extra h, Int.sub_emod, Walsh32,
    ← Int.sub_emod]

#print axioms Walsh32_defect

end BalancedNine.WalshDefect
