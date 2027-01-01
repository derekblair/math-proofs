import MathProofs.HasseJump.ThinBatchCost

/-! # Time to solve the batch and take the disjunction -/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param

private theorem charge {s k t f v : ℕ} (c a : ℕ) (pos : 1 ≤ f) (sum : s ≤ k * (f * v)) :
    t + c * (s+k+1) + a * (k+1) ≤ f * (t + c * (k*v+k+1) + a * (k+1)) := by
  have more (x : ℕ) : x ≤ f*x := by simpa only [one_mul] using Nat.mul_le_mul_right x pos
  have middle : c * (s+k+1) ≤ f * (c * (k*v+k+1)) := by
    calc
      _ ≤ c * (k * (f * v) + f*k + f) :=
        Nat.mul_le_mul_left c (Nat.add_le_add (Nat.add_le_add sum (more k)) pos)
      _ = _ := by ring
  rw [Nat.mul_add f,Nat.mul_add f t]
  exact Nat.add_le_add (Nat.add_le_add (more t) middle) (more _)

variable {M : CostModel}

theorem run_batch {t : Grid → ℕ} {f : ℕ → ℕ} {d : ℕ}
    (run : M.Runs Grid.answer t) (pos : ∀ q, 1 ≤ f q)
    (bound : ∀ y, t y ≤ f y.q * (y.size+1)^d) :
    ∃ p, PolyIn p budget ∧ M.Runs answer (fun x => f (width x.1) * p x) := by
  obtain ⟨u,make,pu⟩ := (batch_time (M := M)).1
  obtain ⟨c,solve⟩ := M.mapList run
  obtain ⟨a,finish⟩ := M.any
  have len : PolyIn (fun x : Formula => calls x.1) budget :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have vol : PolyIn volume budget :=
    PolyIn.comp (f := id) volume_size (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  have pow : PolyIn (fun x => (volume x+1)^d) budget :=
    PolyIn.comp (f := volume) (τ := id) (s := fun i => (i+1)^d) (PolyBounded.succ_pow d) vol
  have cost := (pu.add ((PolyIn.const c).mul (((len.mul pow).add len).add (PolyIn.const 1)))).add
    ((PolyIn.const a).mul (len.add (PolyIn.const 1)))
  refine ⟨_,cost,M.mono (M.of_eq (M.comp (M.comp make solve) finish)
    (fun x => (batch_correct x).symm)) ?_⟩
  intro x
  have each (y : Grid) (hy : y ∈ batch x) : t y ≤ f (width x.1) * (volume x+1)^d := by
    obtain ⟨q,sz⟩ := dimensions x hy
    simpa only [q,sz] using bound y
  have sum := sum_map_le_of_mem each
  rw [batch_length] at sum
  change u x + c * (((batch x).map t).sum + (batch x).length + 1) +
    a * (((batch x).map Grid.answer).length + 1) ≤ _
  rw [List.length_map,batch_length]
  exact charge c a (pos _) sum

end HasseJump.Thin.SAT
