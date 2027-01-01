import MathProofs.HasseJump.CliqueSignedCost

/-! # Returning the packet together with the first answers

The written size is charged independently of running time. Subsequent
batches only require the packet and the new arguments.
-/

namespace HasseJump.Clique.Biclique
open HasseTreedepth Param CountProgram
open Targets (Source)
open Frontier.Transfer.Traversal (universeIndex width_factor)

def deliver (x : Source × Batch) :=
  let q := pack x.1
  (q,reply q x.2)

theorem deliver_time (M : CostModel) :
    ∃ (t : Source × Batch → ℕ) (C e : ℕ), M.Runs deliver t ∧
      ∀ x, t x + csize (deliver x) ≤
        C * (allowance (parameter x.1.1) * (measure x + 1))^e := by
  have both : PTS M fun x : Packet × Batch => (x.1,reply x.1 x.2) :=
    PTS.fst.pair pts_reply
  obtain ⟨t,c,e,h,ht⟩ := Targets.post_time both
  let u := fun x : Source × Batch => Q (universeIndex (treewidth (HasseAdj x.1.1.code.rel)))
  have size : PolyIn (fun x => csize (deliver x)) (fun x => u x + measure x) :=
    PolyIn.comp (f := fun x : Source × Batch => (pack x.1,x.2)) both.2
      (Targets.prepared_size (A := Batch) M)
  obtain ⟨a,j,bound⟩ := size
  refine ⟨t,c+a,e+j,h,fun x => ?_⟩
  let s := allowance (parameter x.1.1) * (measure x + 1)
  have base : u x + 1 ≤ allowance (parameter x.1.1) :=
    (width_factor (treewidth (HasseAdj x.1.1.code.rel))).trans (factor_le x.1.1)
  have space : u x + measure x + 1 ≤ s := by
    refine le_trans ?_ (Nat.mul_le_mul_right (measure x + 1) base)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  have pos : 0 < s := by omega
  have time : t x ≤ c * s^e := (ht x).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (factor_le x.1.1)) _))
  rw [add_mul]
  exact Nat.add_le_add
    (time.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right e j))))
    ((bound x).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left space j).trans
      (Nat.pow_le_pow_right pos (Nat.le_add_left j e)))))

theorem deliver_fpt (M : CostModel) :
    ∃ t, M.Runs deliver t ∧ FPTBound byWidth (fun x => t x + csize (deliver x)) := by
  obtain ⟨t,c,e,h,bound⟩ := deliver_time M
  refine ⟨t,h,fun b => c * allowance b ^ e,e,fun x => ?_⟩
  simpa only [byWidth,mul_pow,Nat.mul_assoc] using bound x

/-- The same machine and polynomial degree work for every exclusion
function. Its value is never computed by the machine. -/
theorem palette_time (M : CostModel) :
    ∃ (t : Source × Batch → ℕ) (e : ℕ), M.Runs deliver t ∧
      ∀ h : ℕ → ℕ, ∃ f : ℕ → ℕ, ∀ x : Source × Batch,
        Thin (HasseAdj x.1.1.code.rel) (h (Search.coverWidth x.1.1)) →
        t x + csize (deliver x) ≤ f (Search.coverWidth x.1.1) * (measure x + 1)^e := by
  obtain ⟨t,run,g,e,bound⟩ := deliver_fpt M
  refine ⟨t,e,run,fun h => ⟨fun k => Param.sup g (k * max 1 (h k)),fun x thin => ?_⟩⟩
  exact (bound x).trans (Nat.mul_le_mul_right _ (Param.le_sup g (parameter_le x.1.1 thin)))

end HasseJump.Clique.Biclique
