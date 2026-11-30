import Mathlib.Data.Nat.Basic

namespace TripodTerminal
def clearLowest (n : Nat) := n &&& (n - 1)

private theorem odd_clear (a : Nat) : clearLowest (2*a+1) = 2*a := by
  unfold clearLowest
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2*a+1)/2=a by omega,show ((2*a+1)-1)/2=a by omega,show (2*a)/2=a by omega]
    cases a.testBit i <;> rfl

private theorem even_clear (a : Nat) (ha : 0<a) :
    clearLowest (2*a) = 2*clearLowest a := by
  unfold clearLowest
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2*a)/2=a by omega,show (2*a-1)/2=a-1 by omega,
      show (2*(a &&& (a-1)))/2=(a &&& (a-1)) by omega, Nat.testBit_and]

/-- The dynamic table predecessor is strictly earlier and differs by explicitly one bit. -/
theorem clearLowest_spec (n : Nat) (hn : 0<n) :
    ∃ j : Nat, clearLowest n < n ∧ n-clearLowest n=2^j ∧
      ∀ i : Nat, (clearLowest n).testBit i = (n.testBit i && decide (i ≠ j)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let a := n/2
    have hpar : n=2*a ∨ n=2*a+1 := by dsimp [a]; omega
    rcases hpar with he | ho
    · have ha : 0<a := by omega
      have hlt : a<n := by omega
      obtain ⟨j,hj,hd,hbits⟩ := ih a hlt ha
      refine ⟨j+1,?_,?_,?_⟩
      · rw [he,even_clear a ha]; omega
      · rw [he,even_clear a ha,Nat.pow_succ,←hd]; omega
      · intro i
        cases i with
        | zero =>
          rw [he,even_clear a ha]
          simp [Nat.testBit_zero]
        | succ i =>
          rw [he,even_clear a ha,Nat.testBit_succ,Nat.testBit_succ,
            show (2 * clearLowest a)/2 = clearLowest a by omega,show (2*a)/2=a by omega,hbits]
          simp
    · refine ⟨0,?_,?_,?_⟩
      · rw [ho,odd_clear]; omega
      · rw [ho,odd_clear]; simp
      · intro i
        cases i with
        | zero =>
          rw [ho,odd_clear]
          simp [Nat.testBit_zero]
        | succ i =>
          rw [ho,odd_clear,Nat.testBit_succ,Nat.testBit_succ,
            show (2*a)/2=a by omega,show (2*a+1)/2=a by omega]
          simp

theorem clearLowest_actual (n : Nat) (hn : 0<n) :
    let j := (n-clearLowest n).log2
    clearLowest n<n ∧ n-clearLowest n=2^j ∧
      ∀ i : Nat, (clearLowest n).testBit i = (n.testBit i && decide (i ≠ j)) := by
  obtain ⟨j,hlt,hd,hbits⟩ := clearLowest_spec n hn
  dsimp
  rw [show (n-clearLowest n).log2=j by rw [hd,Nat.log2_two_pow]]
  exact ⟨hlt,hd,hbits⟩

theorem clearLowest_bit_split (n : Nat) (hn : 0<n) :
    let j := (n-clearLowest n).log2
    ∀ i, n.testBit i = ((clearLowest n).testBit i || decide (i=j)) := by
  obtain ⟨hlt,_,hbit⟩ := clearLowest_actual n hn
  dsimp only at hbit ⊢
  have hj : n.testBit (n - clearLowest n).log2 = true := by
    by_contra hn'
    apply (Nat.ne_of_lt hlt)
    apply Nat.eq_of_testBit_eq
    intro i
    specialize hbit i
    by_cases he : i=(n-clearLowest n).log2
    · subst i
      have false_of_not_true (b : Bool) (h : b ≠ true) : b=false := by
        cases b
        · rfl
        · exact (h rfl).elim
      have hg := false_of_not_true _ hn'
      simpa [hg] using hbit
    · simpa [he] using hbit
  intro i
  rw [hbit]
  by_cases he : i=(n-clearLowest n).log2
  · subst i
    simp [hj]
  · simp [he]

theorem clearLowest_word_index (n : Nat) (hn : 0<n) (h16 : n<65536) :
    (n-clearLowest n).log2 <16 := by
  obtain ⟨_,h,_⟩ := clearLowest_actual n hn
  change n-clearLowest n=2^(n-clearLowest n).log2 at h
  by_contra hn16
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 16 ≤ (n-clearLowest n).log2 by omega)
  change 65536 ≤ 2^(n-clearLowest n).log2 at p
  omega

#print axioms clearLowest_actual
#print axioms clearLowest_bit_split
#print axioms clearLowest_word_index
end TripodTerminal
