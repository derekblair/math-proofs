import MathProofs.DyadicRank.StoredWordStream

/-! Read the head at a local offset, or none on exhaustion. The
suffix is a proof invariant. The actual window contains at most
one element per row, accessed by its offset. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
variable {I : Type} {n : ℕ}

def suffix (L : I → List (Fin n)) (z : I → ℕ) := fun i => (L i).drop (z i)

def window (L : I → List (Fin n)) (z : I → ℕ) := fun i => ((L i)[z i]?).toList

theorem test_window (j : Fin n) (L : I → List (Fin n)) (z : I → ℕ) (i : I) :
    test j (window L z i) = test j (suffix L z i) := by
  unfold window suffix
  rw [← List.head?_drop]
  cases (L i).drop (z i) <;> rfl

variable [LinearOrder I] [Fintype I]

theorem heads_window (L : I → List (Fin n)) (z : I → ℕ) :
    heads (window L z) = heads (suffix L z) := by
  simp only [heads,window,suffix,Option.head?_toList,List.head?_drop]

def tick (n : ℕ) (z : I → ℕ) (u : Finset I) :=
  let a := fun i => Bits.adc (width n) (z i) 0 1
  ((fun i => if i ∈ u then (a i).1 else z i), ∑ i ∈ u, (a i).2)

omit [Fintype I] in
theorem tick_spec (n : ℕ) (z : I → ℕ) (u : Finset I) (hz : ∀ i ∈ u, z i < n) :
    tick n z u = ((fun i => if i ∈ u then z i+1 else z i),u.card * width n) := by
  have h (i : I) (hi : i ∈ u) : Bits.adc (width n) (z i) 0 1 = (z i+1,width n) :=
    Bits.adc_spec _ _ _ _ ((hz i hi).trans_le (Nat.le_pow_clog (by decide) _))
      (by positivity) (by decide)
  dsimp only [tick]
  refine Prod.ext ?_ ?_
  · funext i
    by_cases hi : i ∈ u
    · simp only [ite_eq_left hi,h i hi]
    · simp only [ite_eq_right hi]
  · exact (sum_congr rfl (fun i hi => congrArg Prod.snd (h i hi))).trans
      (by rw [sum_const,Nat.nsmul_eq_mul])

end DyadicRank.StoredStream
