import Std

set_option autoImplicit false

namespace EGIntegerJensen

def squareMass (xs : List Int) : Int := (xs.map (fun x => x*x)).sum

theorem pointwise_tangent (a x : Int) :
    (2*a+1)*x - a*(a+1) ≤ x*x := by
  have hp : 0 ≤ (x-a)*(x-a-1) := by
    by_cases h : x ≤ a
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have he : (x-a)*(x-a-1) = x*x - ((2*a+1)*x - a*(a+1)) := by grind
  omega

theorem pointwise_equal_at_neighbors (a x : Int) (h : x = a ∨ x = a+1) :
    (2*a+1)*x - a*(a+1) = x*x := by
  rcases h with rfl | rfl <;> grind

theorem tangent_lower (xs : List Int) (a : Int) :
    (2*a+1)*xs.sum - (xs.length : Int)*(a*(a+1)) ≤ squareMass xs := by
  induction xs with
  | nil => simp [squareMass]
  | cons x xs ih =>
      have ht := pointwise_tangent a x
      simp only [squareMass, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
      have he : (2*a+1)*(x+xs.sum) - ((xs.length : Int)+1)*(a*(a+1)) =
        ((2*a+1)*x-a*(a+1)) + ((2*a+1)*xs.sum-(xs.length:Int)*(a*(a+1))) := by grind
      omega

theorem tangent_equal_of_balanced (xs : List Int) (a : Int)
    (hb : ∀ x ∈ xs, x=a ∨ x=a+1) :
    (2*a+1)*xs.sum - (xs.length : Int)*(a*(a+1)) = squareMass xs := by
  induction xs with
  | nil => simp [squareMass]
  | cons x xs ih =>
      have h1 := pointwise_equal_at_neighbors a x (hb x (by simp))
      have h2 := ih (fun y hy => hb y (by simp [hy]))
      simp only [squareMass, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at *
      have he : (2*a+1)*(x+xs.sum) - ((xs.length : Int)+1)*(a*(a+1)) =
        ((2*a+1)*x-a*(a+1)) + ((2*a+1)*xs.sum-(xs.length:Int)*(a*(a+1))) := by grind
      omega

def balanced (n r : Nat) (a : Int) : List Int :=
  List.replicate (n-r) a ++ List.replicate r (a+1)

theorem sum_replicate_int (n : Nat) (a : Int) :
    (List.replicate n a).sum = (n : Int)*a := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, List.sum_cons, ih, Int.natCast_succ]
      grind

theorem balanced_specs (n r : Nat) (a : Int) (hr : r ≤ n) :
    (balanced n r a).length = n ∧
    (balanced n r a).sum = (n : Int)*a + (r : Int) ∧
    squareMass (balanced n r a) =
      ((n - r : Nat) : Int)*(a*a) + (r : Int)*((a+1)*(a+1)) ∧
    (∀ x ∈ balanced n r a, x = a ∨ x = a+1) := by
  have hcast : ((n - r : Nat) : Int) = (n : Int) - (r : Int) := Int.ofNat_sub hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [balanced, Nat.sub_add_cancel hr]
  · simp only [balanced, List.sum_append, sum_replicate_int, hcast]
    grind
  · simp only [balanced, squareMass, List.map_append, List.map_replicate,
      List.sum_append, sum_replicate_int]
  · intro x hx
    simp only [balanced, List.mem_append, List.mem_replicate] at hx
    exact hx.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)

/-- For any fixed sum S and positive length n, the square mass attains its
minimum by a list with entries floor(S/n) and floor(S/n)+1, exactly S%n
of the latter. This is valid even for negative S (Euclidean division). -/
theorem exact_integer_jensen (n : Nat) (S : Int) (hn : 0 < n) :
    let a : Int := S / (n : Int)
    let r : Nat := (S % (n : Int)).toNat
    r < n ∧
    (balanced n r a).length = n ∧
    (balanced n r a).sum = S ∧
    squareMass (balanced n r a) =
      ((n - r : Nat) : Int)*(a*a) + (r : Int)*((a+1)*(a+1)) ∧
    ∀ xs : List Int, xs.length = n → xs.sum = S →
      squareMass (balanced n r a) ≤ squareMass xs := by
  dsimp only
  let a : Int := S / (n : Int)
  let r : Nat := (S % (n : Int)).toNat
  have hn' : (0 : Int) < (n : Int) := by omega
  have hr : (r : Int) = S % (n : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg S (by omega))
  have hrs : r < n := by
    have ht := Int.emod_lt_of_pos S hn'
    omega
  have hS : (n : Int)*a + (r : Int) = S := by
    rw [hr]
    exact Int.mul_ediv_add_emod S (n : Int)
  obtain ⟨hl,hs,hf,hb⟩ := balanced_specs n r a (by omega)
  have sumEqual := hs.trans hS
  refine ⟨hrs, hl, sumEqual, hf, ?_⟩
  intro xs hxs hxsum
  have hlo := tangent_lower xs a
  have heq := tangent_equal_of_balanced (balanced n r a) a hb
  rw [hxs,hxsum] at hlo
  rw [hl,sumEqual] at heq
  change squareMass (balanced n r a) ≤ squareMass xs
  rw [← heq]
  exact hlo

def classTangent (xs : List Int) (a : Int) : Int :=
  (2*a+1)*xs.sum - (xs.length : Int)*(a*(a+1))

/-- Sum independent integer Jensen bounds for ordinary line classes, where
the entries of each list are that class's per-line branch sums. -/
theorem classwise_tangent (classes : List (List Int × Int)) :
  (classes.map (fun c => classTangent c.1 c.2)).sum ≤
    (classes.map (fun c => squareMass c.1)).sum := by
  induction classes with
  | nil => simp
  | cons c cs ih =>
      have h : classTangent c.1 c.2 ≤ squareMass c.1 := tangent_lower c.1 c.2
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The midpoint identity and branch-square upper bound are graph premises.
This bridge converts classwise tangents into the exact integer lower bound on
twice the unoriented midpoint path count. -/
theorem midpoint_lower_from_classes (classes : List (List Int × Int))
    (paths portSquareMass portSquareUpper : Int)
    (hmidpoint : 2*paths + portSquareMass =
      (classes.map (fun c => squareMass c.1)).sum)
    (hupper : portSquareMass ≤ portSquareUpper) :
    (classes.map (fun c => classTangent c.1 c.2)).sum - portSquareUpper ≤ 2*paths := by
  have h := classwise_tangent classes
  omega

#print axioms tangent_lower
#print axioms midpoint_lower_from_classes
#print axioms exact_integer_jensen

end EGIntegerJensen
