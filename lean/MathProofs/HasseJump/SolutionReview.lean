import MathProofs.HasseJump.SolutionCost
import MathProofs.HasseJump.WitnessRowsCost

/-! # Comparing a received value or guess with the producer

Charge a full run on the order plus a polynomial pass on its result
and the external data. In particular, no claimed width is used as a
resource bound. The comparison with the optimum accepts every tie.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Finset

theorem solution_sizePoly : SizePoly solution := by
  have n : PolyIn (fun P : Poset => P.code.N) csize :=
    PolyIn.self.mono fun P => P.code.N_le_csize
  have sq := n.mul n
  have records := ((PolyIn.const 2).mul n).add (PolyIn.const 1)
  have row := (sq.add n).add (PolyIn.const 4)
  have total := (((records.mul row).add sq).add ((PolyIn.const 6).mul n)).add (PolyIn.const 10)
  exact total.mono fun P => solutionBit_size P (solution_checked P)

variable {M : CostModel} {A B : Type} [Code A] [Code B]

theorem review_time {post : (Poset × A) × Solution → B} (finish : PTS M post) :
    ∃ (time : Poset × A → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × A => post (x,solution x.1)) time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + 1) *
        (csize x + 1))^E := by
  obtain ⟨u,c,e,run,hu⟩ := solution_time M
  obtain ⟨v,check,hv⟩ := finish.1
  obtain ⟨a,keep⟩ := M.ident (α := Poset × A)
  obtain ⟨b,order⟩ := M.fst (α := Poset) (β := A)
  let U := fun x : Poset × A => Q (universeIndex (treewidth (HasseAdj x.1.code.rel)))
  let s := fun x => U x + csize x
  have raw : PolyIn csize s := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have param : PolyIn U s := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have input : PolyIn (fun x : Poset × A => csize x.1) s := raw.mono csize_fst_le
  have n : PolyIn (fun x : Poset × A => x.1.code.N) s :=
    input.mono fun x => x.1.code.N_le_csize
  have base := (param.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => c * i^e) id :=
    ⟨c,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have left : PolyIn (fun x : Poset × A => u x.1) s :=
    (PolyIn.comp (f := fun x => (U x + 1)*(x.1.code.N+1)) power base).mono fun x => hu x.1
  have size : PolyIn (fun x : Poset × A => csize (x,solution x.1)) s := by
    change PolyIn (fun x : Poset × A => csize x + csize (solution x.1) + 1) s
    exact (raw.add (PolyIn.comp (f := fun x : Poset × A => x.1) solution_sizePoly input)).add
      (PolyIn.const 1)
  have right := PolyIn.comp (f := fun x : Poset × A => (x,solution x.1)) hv size
  exact product_time (M := M) (U := U) (D := csize)
    (F := fun x : Poset × A => post (x,solution x.1))
    ⟨_,M.comp (M.pair keep (M.comp order run)) check,
      ((PolyIn.const a).add ((PolyIn.const b).add left)).add right⟩

def optimalBit (P : Poset) (q : ℕ × List ℕ) : Bool :=
  witnessBit P q && decide (q.1 = (jumpResult P).1)

theorem optimalBit_iff (P : Poset) (q : ℕ × List ℕ) :
    optimalBit P q = true ↔ ∃ v ∈ minJumpExts (R := P.code.rel) univ,
      q.2 = v.map Fin.val ∧ q.1 = jumps (R := P.code.rel) v := by
  rw [optimalBit,Bool.and_eq_true,decide_eq_true_eq,optimal_witness_iff]

theorem optimalBit_time (M : CostModel) :
    ∃ (time : Poset × ℕ × List ℕ → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × ℕ × List ℕ => optimalBit x.1 x.2) time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + 1) *
        (csize x + 1))^E := by
  have post : PTS M fun z : (Poset × ℕ × List ℕ) × Solution =>
      witnessBit z.1.1 z.1.2 && decide (z.1.2.1 = z.2.1.1) :=
    (pts_up pts_witnessBit).and' (PTS.eq' PTS.fst.snd'.fst' PTS.snd.fst'.fst')
  exact review_time post

/-- Compare to the first successful guess computed from the order, so
even for a false claim the cost need not involve probes at that claim. -/
theorem firstBit_time (M : CostModel) :
    ∃ (time : Poset × ℕ → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × ℕ => firstBit x.1 x.2) time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + 1) *
        (csize x + 1))^E := by
  have post : PTS M fun z : (Poset × ℕ) × Solution => decide (z.1.2 = z.2.2.1) :=
    PTS.eq' PTS.fst.snd' PTS.snd.snd'.fst'
  obtain ⟨time,c,e,run,bound⟩ := review_time post
  refine ⟨time,c,e,M.of_eq run ?_,bound⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [firstBit_iff,decide_eq_true_eq] <;> rfl

end HasseJump.Frontier.Transfer.Traversal
