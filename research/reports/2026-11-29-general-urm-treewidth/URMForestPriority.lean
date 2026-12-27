import URMTransition

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {I E W : Type} [LinearOrder E] [LinearOrder W]

/-- Earlier occurrences have larger keys. The smaller identifier wins
a tie in the descending stable sort. -/
def priority (w : E → W) (i : E) : W ×ₗ OrderDual E :=
  toLex (w i,OrderDual.toDual i)

theorem priority_le (w : E → W) (i j : E) :
    priority w i ≤ priority w j ↔ w i ≤ w j ∧ (w i = w j → j ≤ i) :=
  by rw [Prod.Lex.le_iff'] <;> rfl

theorem priority_lt (w : E → W) (i j : E) :
    priority w i < priority w j ↔ w i < w j ∨ (w i = w j ∧ j < i) :=
  by rw [Prod.Lex.lt_iff] <;> rfl

/-- Refine the order of the actual merge sort. Keeping the map out of
the live subtype explicit avoids identifying occurrences at a join. -/
theorem stable (w : E → W) (f : I → E) (xs : List I)
    (asc : xs.Pairwise (fun i j => f i ≤ f j)) :
    (xs.mergeSort fun i j => decide (w (f j) ≤ w (f i))).Pairwise
      (fun i j => priority w (f j) ≤ priority w (f i)) := by
  let cmp : I → I → Bool := fun i j => decide (w (f j) ≤ w (f i))
  have tr : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    intro i j k
    simp only [cmp,decide_eq_true_eq]
    exact fun a b => b.trans a
  have tot : ∀ i j, (cmp i j || cmp j i) = true := by
    intro i j
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  change (xs.mergeSort cmp).Pairwise _
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp asc
    obtain ⟨l,r,whole,tail,early⟩ := List.mergeSort_cons tr tot x xs
    have sorted := List.pairwise_mergeSort tr tot (x::xs)
    rw [whole] at sorted ⊢
    have smaller := ih rest
    rw [tail] at smaller
    obtain ⟨hl,hr,cross⟩ := List.pairwise_append.mp smaller
    have late := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    refine List.pairwise_append.mpr ⟨hl,List.pairwise_cons.mpr ⟨?_,hr⟩,?_⟩
    · intro y hy
      have mem : y ∈ xs := List.mem_mergeSort.mp (show y ∈ xs.mergeSort cmp by
        rw [tail]
        exact List.mem_append.mpr (.inr hy))
      exact (priority_le w _ _).mpr ⟨of_decide_eq_true (late y hy),fun _ => first y mem⟩
    · intro y hy z hz
      rcases List.mem_cons.mp hz with eq|inside
      · subst z
        have lt : w (f x) < w (f y) := by
          apply lt_of_not_ge
          intro h
          have bad := early y hy
          have hit : cmp x y = true := decide_eq_true h
          simp only [hit,Bool.not_true,Bool.false_eq_true] at bad
        exact ((priority_lt w _ _).mpr (.inl lt)).le
      · exact cross y hy z inside

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.priority_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.priority_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.stable
