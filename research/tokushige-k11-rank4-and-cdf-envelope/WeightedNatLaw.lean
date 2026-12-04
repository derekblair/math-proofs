import Std

namespace WeightedNatLaw
abbrev Law := List (Nat × Nat)
def expect (f : Nat → Nat) : Law → Nat
  | [] => 0
  | (x,w)::xs => w*f x + expect f xs

def mass (a : Law) : Nat := expect (fun _ => 1) a
/-- Inclusive upper-tail mass; a strict tail above k is tail (k+1). -/
def tail (k : Nat) (a : Law) : Nat := expect (fun x => if k ≤ x then 1 else 0) a
/-- The ascending comparison a ≤st b: b is the law with larger upper tails. -/
def Dominates (a b : Law) : Prop := mass a = mass b ∧ ∀ k, tail k a ≤ tail k b
def Increasing (f : Nat → Nat) : Prop := ∀ ⦃x y⦄, x ≤ y → f x ≤ f y

theorem expect_const (c : Nat) (a : Law) : expect (fun _ => c) a = c * mass a := by
  induction a with
  | nil => simp [expect, mass]
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    simp [mass, expect, Nat.mul_add, Nat.mul_comm c w] at *
    exact ih

theorem expect_pointwise (a : Law) {f g : Nat → Nat}
    (h : ∀ x, f x ≤ g x) : expect f a ≤ expect g a := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left w (h v)) ih

theorem expect_clip_succ (f : Nat → Nat) (hf : Increasing f) (a : Law) (k : Nat) :
    expect (fun x => f (min x (k+1))) a =
      expect (fun x => f (min x k)) a + (f (k+1)-f k)*tail (k+1) a := by
  induction a with
  | nil => simp [expect, tail]
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    change w*f (min x (k+1)) + expect (fun x => f (min x (k+1))) zs =
      (w*f (min x k) + expect (fun x => f (min x k)) zs) +
        (f (k+1)-f k)*(w*(if k+1 ≤ x then 1 else 0) + tail (k+1) zs)
    rw [ih]
    by_cases h : k+1 ≤ x
    · have hk : k ≤ x := by omega
      have hv : f k + (f (k+1)-f k) = f (k+1) := by
        have := hf (show k ≤ k+1 by omega)
        omega
      simp only [Nat.min_eq_right h, Nat.min_eq_right hk, h, ite_true, Nat.mul_one,
        Nat.mul_add]
      have hw : w*f (k+1) = w*f k + w*(f (k+1)-f k) := by
        calc
          w*f (k+1) = w*(f k + (f (k+1)-f k)) := congrArg (w * ·) hv.symm
          _ = _ := Nat.mul_add ..
      rw [hw]
      ac_rfl
    · have hx : x ≤ k := by omega
      have hx' : x ≤ k+1 := by omega
      simp only [Nat.min_eq_left hx, Nat.min_eq_left hx', h, ite_false, Nat.mul_zero,
        Nat.zero_add, Nat.add_assoc]

theorem clipped_compare (a b : Law) (h : Dominates a b) (f : Nat → Nat)
    (hf : Increasing f) (k : Nat) :
    expect (fun x => f (min x k)) a ≤ expect (fun x => f (min x k)) b := by
  induction k with
  | zero =>
    simp only [Nat.min_zero, expect_const, h.1, Nat.le_refl]
  | succ k ih =>
    rw [expect_clip_succ f hf a k, expect_clip_succ f hf b k]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h.2 (k+1)))

def bound : Law → Nat
  | [] => 0
  | (x,_)::xs => max x (bound xs)

theorem expect_clip_eq (a : Law) (f : Nat → Nat) (k : Nat) (hk : bound a ≤ k) :
    expect (fun x => f (min x k)) a = expect f a := by
  induction a with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    change max x (bound zs) ≤ k at hk
    have hx : x ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
    have hs : bound zs ≤ k := Nat.le_trans (Nat.le_max_right _ _) hk
    simp only [expect, Nat.min_eq_left hx, ih hs]

theorem expect_compare (a b : Law) (h : Dominates a b) (f : Nat → Nat)
    (hf : Increasing f) : expect f a ≤ expect f b := by
  let k := max (bound a) (bound b)
  have hc := clipped_compare a b h f hf k
  rwa [expect_clip_eq a f k (Nat.le_max_left _ _),
    expect_clip_eq b f k (Nat.le_max_right _ _)] at hc

def conv (a b : Law) : Law :=
  a.flatMap (fun x => b.map (fun y => (x.1 + y.1, x.2*y.2)))

theorem expect_append (f : Nat → Nat) (a b : Law) :
    expect f (a ++ b) = expect f a + expect f b := by
  induction a with
  | nil => simp [expect]
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    simp [expect, ih, Nat.add_assoc]

theorem expect_conv (a b : Law) (f : Nat → Nat) :
    expect f (conv a b) = expect (fun x => expect (fun y => f (x+y)) b) a := by
  have hm (x w : Nat) : expect f (b.map (fun y => (x+y.1,w*y.2))) =
      w * expect (fun y => f (x+y)) b := by
    induction b with
    | nil => simp [expect]
    | cons z zs ih =>
      rcases z with ⟨y,v⟩
      simp [expect, ih, Nat.mul_add, Nat.mul_assoc]
  induction a with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨x,w⟩
    simp only [conv, List.flatMap_cons, expect_append] at ih ⊢
    rw [hm]
    simp [expect, ih]

theorem increasing_tail_test (k : Nat) : Increasing (fun x => if k ≤ x then 1 else 0) := by
  intro x y h
  by_cases hx : k ≤ x
  · have hy := Nat.le_trans hx h
    simp [hx, hy]
  · simp [hx]

theorem mass_conv (a b : Law) : mass (conv a b) = mass a * mass b := by
  unfold mass
  rw [expect_conv]
  simpa [mass, Nat.mul_comm] using expect_const (mass b) a

theorem expect_conv_compare (a b c d : Law) (hab : Dominates a b) (hcd : Dominates c d)
    (f : Nat → Nat) (hf : Increasing f) : expect f (conv a c) ≤ expect f (conv b d) := by
  rw [expect_conv, expect_conv]
  calc
    _ ≤ expect (fun x => expect (fun y => f (x+y)) d) a := by
      apply expect_pointwise
      intro x
      apply expect_compare c d hcd
      intro y z h
      exact hf (Nat.add_le_add_left h x)
    _ ≤ _ := by
      apply expect_compare a b hab
      intro x y h
      exact expect_pointwise d (fun z => hf (Nat.add_le_add_right h z))

/-- Independent additive convolution is monotone in both law arguments. -/
theorem conv_dominates (a b c d : Law) (hab : Dominates a b) (hcd : Dominates c d) :
    Dominates (conv a c) (conv b d) := by
  constructor
  · rw [mass_conv, mass_conv, hab.1, hcd.1]
  · intro k
    exact expect_conv_compare a b c d hab hcd _ (increasing_tail_test k)

theorem dominates_iff_expect_compare (a b : Law) (hm : mass a = mass b) :
    Dominates a b ↔ ∀ f : Nat → Nat, Increasing f → expect f a ≤ expect f b := by
  constructor
  · intro h f hf
    exact expect_compare a b h f hf
  · intro h
    exact ⟨hm, fun k => h _ (increasing_tail_test k)⟩

#print axioms dominates_iff_expect_compare
#print axioms expect_compare
#print axioms conv_dominates
end WeightedNatLaw
