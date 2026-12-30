import MathProofs.HasseJump.CountingBinaryCost

/-! # Executing the counting reduction with a binary counter

The counter takes only the promised order instance. Its caller attaches
each original question to the returned digits and decodes the list once.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param

noncomputable def binaryAnswer (y : Four) :=
  digits (countFour y).size 2 (countFour y)

theorem unpack_answer (y : Four) : unpack (binaryAnswer y) = countFour y :=
  unpack_digits _ (countFour y) (Nat.size_le.mp le_rfl)

theorem binaryAnswer_size :
    PolyIn (fun y => csize (binaryAnswer y)) fours.size := by
  have n : PolyIn fours.size fours.size := PolyIn.self
  have len : PolyIn (fun y => (countFour y).size) fours.size :=
    ((n.mul n).add (PolyIn.const 1)).mono answer_bits
  exact (((PolyIn.const 3).mul len).add (PolyIn.const 1)).mono fun y =>
    digit_size _ (countFour y)

private theorem factorial_bound (n : ℕ) :
    ∃ k : ℕ, n.factorial ≤ 2^k ∧ 2*k ≤ n*n := by
  induction n with
  | zero => exact ⟨0,le_refl _,le_refl _⟩
  | succ n ih =>
    obtain ⟨k,fac,small⟩ := ih
    refine ⟨n+k,?_,?_⟩
    · rw [Nat.factorial_succ,pow_add]
      exact Nat.mul_le_mul (show n+1 ≤ 2^n from Nat.lt_two_pow_self) fac
    · rw [Nat.succ_mul n n.succ,Nat.mul_succ n n]
      omega

private theorem matrix_bound (p : PosetCode) :
    2*(p.N*p.N)+3 ≤ csize p := by
  have row (l : List Bool) : 2*l.length+1 ≤ csize l := by
    induction l with
    | nil => exact le_refl _
    | cons b l ih =>
      rw [List.length_cons,csize_cons]
      have := one_le_csize b
      omega
  let line := fun i => (List.finRange p.N).map (p.lt i)
  have rows (l : List (Fin p.N)) : 2*(l.length*p.N)+1 ≤ csize (l.map line) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h : 2*p.N+1 ≤ csize (line i) := by
        simpa only [line,List.length_map,List.length_finRange] using row (line i)
      rw [List.length_cons,Nat.succ_mul l.length p.N,List.map_cons,csize_cons]
      omega
  have h := rows (List.finRange p.N)
  rw [List.length_finRange] at h
  change 2*(p.N*p.N)+3 ≤ csize p.N + csize ((List.finRange p.N).map line) + 1
  have := one_le_csize p.N
  omega

/-- A complete binary answer, including its pairing node, fits inside
the original tagged question's size budget. -/
theorem bits_le (q : Tagged) : csize (bits q) ≤ 2 * csize q := by
  let p := q.2.val.val.1.code
  have a : countFour q.2 ≤ p.count := Finset.card_le_card (fun _ hw => (mem_minJumpExts.mp hw).1)
  have b : p.count ≤ p.N.factorial := by
    have h := extCount_le_factorial (lt := p.rel) (Finset.univ : Finset (Fin p.N))
    rwa [Finset.card_univ,Fintype.card_fin] at h
  obtain ⟨k,fac,small⟩ := factorial_bound p.N
  have more : 2^k < 2^(k+1) := Nat.pow_lt_pow_succ (by decide)
  have len : (countFour q.2).size ≤ k+1 :=
    Nat.size_le.mpr (((a.trans b).trans fac).trans_lt more)
  have code : csize q = csize q.1 + (csize p + csize q.2.val.val.2 + 1) + 1 := rfl
  have mat := matrix_bound p
  have ds := digit_size (countFour q.2).size (countFour q.2)
  rw [bits,csize_prod]
  omega

/-- Linear storage including every retained question, even for repeated
queries and the empty order. This estimate assumes no counter. -/
theorem mail_size (qs : List Tagged) : csize (qs.map bits) ≤ 2 * csize qs := by
  induction qs with
  | nil => exact Nat.le_succ _
  | cons q qs ih =>
    rw [List.map_cons,csize_cons,csize_cons]
    have := bits_le q
    omega

/-- The cost of decoding one answer is polynomial in the vertex count. -/
theorem countFour_of_binary {M : CostModel} (h : FPTComputable M fours binaryAnswer) :
    FPTComputable M fours countFour := by
  obtain ⟨_,write,hw⟩ := h
  obtain ⟨v,read,pv⟩ := (unpack_time (M := M)).1
  obtain ⟨c,e,cost⟩ := PolyIn.comp (f := binaryAnswer) pv binaryAnswer_size
  have hv : FPTBound fours (fun y => v (binaryAnswer y)) := ⟨fun _ => c,e,cost⟩
  exact ⟨_,M.of_eq (M.comp write read) (fun y => (unpack_answer y).symm),
    WeightedCNF.sum_time hw hv⟩

end HasseJump.AnchorOrder.Batch

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch fours)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

/-- The first run asks all questions and evaluates the counter on every
occurrence. The second recovers the source count from the resulting mail.
Both list sizes are included in the same bound as the runs. -/
theorem binary_run (h : FPTComputable M fours Batch.binaryAnswer) :
    ∃ t u, M.Runs (fun x => (r.ask x).map Batch.bits) t ∧ M.Runs r.readBits u ∧
      FPTBound P.base fun x => t x + u (x,(r.ask x).map Batch.bits) +
        csize (r.ask x) + csize ((r.ask x).map Batch.bits) := by
  obtain ⟨t,u,ask,read,cost⟩ := r.binary_cost
  obtain ⟨v,reply,hv⟩ := r.tagged_time (answer := Batch.binaryAnswer) h
  obtain ⟨f,e,bound⟩ := sum_time cost hv
  refine ⟨_,u,M.comp ask reply,read,f,e,fun x => ?_⟩
  apply le_trans _ (bound x)
  apply le_of_eq
  change t x + v (r.ask x) + u (x,(r.ask x).map Batch.bits) +
    csize (r.ask x) + csize ((r.ask x).map Batch.bits) = _
  ac_rfl

theorem binary_transcript (h : FPTComputable M fours Batch.binaryAnswer) :
    FPTComputable M P.base fun x => (r.ask x).map Batch.bits := by
  obtain ⟨t,_,emit,_,f,e,bound⟩ := r.binary_run h
  refine ⟨t,emit,f,e,fun x => ?_⟩
  have := bound x
  dsimp only at this
  omega

include r in
/-- Use the same transcript run for recovery, saving the source input once. -/
theorem fpt_of_binary (h : FPTComputable M fours Batch.binaryAnswer) :
    FPTComputable M P.base P.value := by
  obtain ⟨t,u,emit,read,f,e,bound⟩ := r.binary_run h
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  have total : FPTBound P.base (fun x => t x + u (x,(r.ask x).map Batch.bits)) := by
    refine ⟨f,e,fun x => ?_⟩
    have := bound x
    dsimp only at this ⊢
    omega
  have copy : FPTBound P.base (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  obtain ⟨g,d,cost⟩ := sum_time copy total
  refine ⟨_,M.of_eq (M.comp (M.pair save emit) read) (fun x => (r.readBits_eq x).symm),
    g,d,fun x => ?_⟩
  exact (Nat.add_assoc a (t x) (u (x,(r.ask x).map Batch.bits))).le.trans (cost x)

end HasseJump.WeightedCNF.JumpReduction
