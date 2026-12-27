import MathProofs.HasseJump.AnchorFour

/-! # Cost of the vector of exact replies conditional on a counter

The counter may insist on the stronger diameter-four promise. It is
applied to each target in place, with no conversion of its output
to a unary list of tally marks.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param

def counting : Parameterized where
  I := Batch
  size := csize
  param x := x.1 + x.2.2.1

private def allowance (f : ℕ → ℕ) (x : Batch) := budget x + f (2*x.2.2.1)

private theorem to_fpt {f : ℕ → ℕ} {t : Batch → ℕ} (h : PolyIn t (allowance f)) :
    FPTBound counting t := by
  obtain ⟨c,e,b⟩ := h
  refine ⟨fun n => c * (2^n + Param.sup f (2*n) + 1)^e,e,fun x => ?_⟩
  let n := counting.param x
  have k : x.1 ≤ n := Nat.le_add_right _ _
  have a : x.2.2.1 ≤ n := Nat.le_add_left _ _
  have p := Nat.pow_le_pow_right (n := 2) (by decide) k
  have s := Param.le_sup f (Nat.mul_le_mul_left 2 a)
  change _ ≤ c * (2^n + Param.sup f (2*n) + 1)^e * (csize x + 1)^e
  rw [mul_assoc,← mul_pow]
  refine (b x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  unfold allowance budget
  rw [Nat.mul_add, Nat.mul_one]
  have le := Nat.le_mul_of_pos_left (csize x)
    (show 0 < 2^n + Param.sup f (2*n) + 1 by omega)
  omega

theorem answers_fpt {M : CostModel} (h : FPTComputable M fours countFour) :
    FPTComputable M counting answers := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨a,first⟩ := M.fst (α := ℕ) (β := Four)
  obtain ⟨b,second⟩ := M.snd (α := ℕ) (β := Four)
  have step : M.Runs reply (fun q => a + (b + t q.2)) := M.pair first (M.comp second run)
  obtain ⟨c,mapped⟩ := M.mapList step
  obtain ⟨⟨u,make,time⟩,small⟩ := requests_time (M := M)
  refine ⟨_,M.comp make mapped,to_fpt (f := f) ?_⟩
  have base : PolyIn budget (allowance f) := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have param : PolyIn (fun x : Batch => f (2*x.2.2.1)) (allowance f) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have size := PolyIn.comp (f := id) small base
  have len : PolyIn (fun x => (requests x).length) (allowance f) :=
    size.mono fun _ => length_le_csize _
  have power : PolyIn (fun n : ℕ => (n+1)^e) id := ⟨1,e,fun _ => by simp⟩
  have each := (PolyIn.const a).add ((PolyIn.const b).add
    (param.mul (PolyIn.comp (f := fun x => csize (requests x)) power size)))
  refine (PolyIn.comp (f := id) time base).add ((PolyIn.const c).mul ?_)
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun x => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro q m
  have hq := bound q.2
  rw [request_param m] at hq
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (request_size m)) e)))
    b) a

end HasseJump.AnchorOrder.Batch
