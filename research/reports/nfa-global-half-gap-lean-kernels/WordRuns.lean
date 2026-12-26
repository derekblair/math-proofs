import SupportMatrices

namespace GlobalGapWords

open GlobalGapMatrix
open Finset Matrix
variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q]

def word (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) : Matrix Q Q ℕ :=
  (w.map A).prod

theorem word_append (A : Alphabet → Matrix Q Q ℕ) (u v : List Alphabet) :
    word A (u++v)=word A u*word A v := by
  simp [word]

def repeated (w : List Alphabet) : ℕ → List Alphabet
  | 0 => []
  | n+1 => repeated w n ++ w

theorem word_repeated (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (n : ℕ) :
    word A (repeated w n)=(word A w)^n := by
  induction n with
  | zero => simp [word,repeated]
  | succ n ih => rw [repeated, word_append, ih, pow_succ]

theorem length_repeated (w : List Alphabet) (n : ℕ) :
    (repeated w n).length=n*w.length := by
  induction n with
  | zero => simp [repeated]
  | succ n ih => simp [repeated,ih,Nat.add_mul]

def score (A : Alphabet → Matrix Q Q ℕ) (I F : Finset Q) (w : List Alphabet) : ℕ :=
  ∑ i ∈ I, ∑ j ∈ F, word A w i j

theorem entry_le_score (A : Alphabet → Matrix Q Q ℕ) (I F : Finset Q)
    (s t : Q) (hs : s ∈ I) (ht : t ∈ F) (w : List Alphabet) :
    word A w s t ≤ score A I F w := by
  unfold score
  have h₁ : word A w s t ≤ ∑ j ∈ F, word A w s j :=
    single_le_sum (f := fun j => word A w s j) (fun _ _ => Nat.zero_le _) ht
  have h₂ : (∑ j ∈ F, word A w s j) ≤ ∑ i ∈ I, ∑ j ∈ F, word A w i j :=
    single_le_sum (f := fun i => ∑ j ∈ F, word A w i j) (fun _ _ => Nat.zero_le _) hs
  exact le_trans h₁ h₂

/-- Same-SCC unit bound: positive access, return and exit words exclude
two paths with any common outward label under the global polynomial promise. -/
theorem unit_with_return (A : Alphabet → Matrix Q Q ℕ) (I F : Finset Q)
    (d C : ℕ) (bound : ∀ w, score A I F w ≤ C*(w.length+1)^d)
    (s t p q : Q) (hs : s∈I) (ht : t∈F)
    (u w v z : List Alphabet) (hu : 0 < word A u s p)
    (hv : 0 < word A v q p) (hz : 0 < word A z p t) :
    word A w p q ≤ 1 := by
  by_contra h
  have hw : 2 ≤ word A w p q := by omega
  let K := u.length+w.length+v.length+z.length+1
  refine no_uniform_exponential_bound d ((C:ℝ)*(K:ℝ)^d) (by positivity) ?_
  intro n
  let W := u ++ repeated (w++v) n ++ z
  have low : 2^n ≤ score A I F W := by
    refine le_trans ?_ (entry_le_score A I F s t hs ht W)
    dsimp [W]
    rw [word_append, word_append, word_repeated, word_append]
    exact return_walk_pumps (word A u) (word A w) (word A v) (word A z) p q s t hu hz hw hv n
  have len : W.length+1 ≤ K*(n+1) := by
    dsimp [W, K]
    simp only [List.length_append,length_repeated]
    nlinarith [Nat.zero_le (n*u.length), Nat.zero_le (n*z.length)]
  have upper : (2:ℕ)^n ≤ C*(K*(n+1))^d :=
    le_trans low ((bound W).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)))
  have upper' : (2:ℝ)^n≤(C:ℝ)*((K:ℝ)*((n:ℝ)+1))^d := by exact_mod_cast upper
  rw [mul_pow, ← mul_assoc] at upper'
  exact upper'

#print axioms word_append
#print axioms word_repeated
#print axioms entry_le_score
#print axioms unit_with_return
end GlobalGapWords
