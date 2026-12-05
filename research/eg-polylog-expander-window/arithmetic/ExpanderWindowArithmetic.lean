import Init.Omega

namespace ExpanderWindowArithmetic

def AddShift (d : Nat) (Q : Nat → Prop) (x : Nat) : Prop :=
  Q x ∨ ∃ y, Q y ∧ x = y+d

def Binary : Nat → Nat → Prop
  | 0 => fun x => x=0
  | k+1 => AddShift (2^k) (Binary k)

theorem addShift_iff (Q : Nat → Prop) (a d x : Nat)
    (h : ∀ y, Q y ↔ y ≤ a) (hd : d ≤ a+1) :
    AddShift d Q x ↔ x ≤ a+d := by
  constructor
  · intro hx
    rcases hx with hx | ⟨y, hy, e⟩
    · have := (h x).mp hx
      omega
    · have := (h y).mp hy
      omega
  · intro hx
    by_cases hxa : x ≤ a
    · exact Or.inl ((h x).mpr hxa)
    · right
      have hxd : d ≤ x := by omega
      refine ⟨x-d, (h (x-d)).mpr ?_, ?_⟩ <;> omega

theorem binary_iff (k x : Nat) : Binary k x ↔ x < 2^k := by
  induction k generalizing x with
  | zero => simp [Binary]
  | succ k ih =>
    have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have h : ∀ y, Binary k y ↔ y ≤ 2^k-1 := by
      intro y
      rw [ih]
      omega
    rw [Binary, addShift_iff _ _ _ _ h (by omega), Nat.pow_succ]
    omega

def Repeat (d : Nat) (Q : Nat → Prop) : Nat → Nat → Prop
  | 0 => Q
  | j+1 => AddShift d (Repeat d Q j)

theorem repeat_iff (d : Nat) (Q : Nat → Prop) (a j x : Nat)
    (h : ∀ y, Q y ↔ y ≤ a) (hd : d ≤ a+1) :
    Repeat d Q j x ↔ x ≤ a+j*d := by
  induction j generalizing x with
  | zero => simp [Repeat, h]
  | succ j ih =>
      rw [Repeat, addShift_iff _ _ _ _ ih (by omega), Nat.succ_mul]
      omega

/-- In half-length units, {1,2,...,2^k} as powers of two together with
    j repeats of the largest weight realize every integer through
    2^(k+1)−1+j*2^k. Double to obtain the exact even increment window. -/
theorem binary_with_repeats (k j x : Nat) :
    Repeat (2^k) (Binary (k+1)) j x ↔ x ≤ 2^(k+1)-1+j*2^k := by
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  apply repeat_iff
  · intro y
    rw [binary_iff, Nat.pow_succ]
    omega
  · rw [Nat.pow_succ]
    omega

/-- Nonmonotone baselines are allowed. Adjacent overlap alone fills the interval
    from the initial lower bound to the last upper bound. -/
theorem prefix_overlap (lo hi : Nat → Nat) (last x : Nat)
    (hproper : ∀ i, i ≤ last → lo i ≤ hi i)
    (hshare : ∀ i, i < last → lo (i+1) ≤ hi i ∧ lo i ≤ hi (i+1))
    (hfirst : lo 0 ≤ x) (hfinish : x ≤ hi last) :
    ∃ i, i ≤ last ∧ lo i ≤ x ∧ x ≤ hi i := by
  induction last with
  | zero => exact ⟨0, Nat.le_refl _, hfirst, hfinish⟩
  | succ last ih =>
    by_cases hx : lo (last+1) ≤ x
    · exact ⟨last+1, Nat.le_refl _, hx, hfinish⟩
    · have ht := (hshare last (by omega)).1
      have ⟨i, hi', hlow, hhigh⟩ :=
        ih (fun i hi => hproper i (by omega))
           (fun i hi => hshare i (by omega)) (by omega)
      exact ⟨i, by omega, hlow, hhigh⟩

#print axioms binary_iff
#print axioms binary_with_repeats
#print axioms prefix_overlap

end ExpanderWindowArithmetic
