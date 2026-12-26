import URMArithmetic

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth URMChoice

def branchBits (b : ℕ) := (Nat.log 2 (b+1)+4)*(7*b+1)+1

theorem branch_power (b : ℕ) : branches b ≤ 2^(branchBits b) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)
  have base : 7*b+2 ≤ 2^(Nat.log 2 (b+1)+4) := by
    rw [show Nat.log 2 (b+1)+4 = Nat.log 2 (b+1)+1+3 by omega,pow_add]
    omega
  have pow := Nat.pow_le_pow_left base (7*b+1)
  have pos : 0 < (7*b+2)^(7*b+1) := by positivity
  rw [branches,branchBits,Nat.pow_succ 2 _,pow_mul]
  omega

theorem history_power (b d : ℕ) : branches b ^ d < 2^(branchBits b * d + 1) := by
  rw [pow_succ,pow_mul]
  have h := Nat.pow_le_pow_left (branch_power b) d
  have pos : 0 < (2^(branchBits b))^d := by positivity
  omega

theorem scaled_power (m B : ℕ) : m * 2^B < 2^(Nat.log 2 m + 1 + B) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
    (by positivity)

/-- A schoolbook convolution accumulator. The list can be a prefix
of the degree splits in either order, or any list of index pairs. -/
noncomputable def dot (p q : Poly) (indices : List (ℕ × ℕ)) :=
  (indices.map fun ij => p.coeff ij.1 * q.coeff ij.2).sum

theorem dot_bound (p q : Poly) (L K : ℕ) (hl : ∀ i, (p.coeff i).natAbs ≤ L)
    (hr : ∀ i, (q.coeff i).natAbs ≤ K) (indices : List (ℕ × ℕ)) :
    (dot p q indices).natAbs ≤ indices.length * (L*K) := by
  induction indices with
  | nil => simp [dot]
  | cons ij rest ih =>
    simp only [dot,List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul] at ih ⊢
    rw [Nat.add_comm (rest.length * (L*K))]
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hl _) (hr _)) ih

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td l r : NiceTD V}

theorem stored_bits (a : Input V) (valid : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (k : State (t+1)) (v : Value Poly)
    (mem : (k,v) ∈ table (compile Polynomial.X (schedule a td f))) :
    v.1.natAbs < 2^(Nat.log 2 td.introEdges.card + 1 + B) ∧
    ∀ i, (v.2.coeff i).natAbs < 2^(branchBits (t+1) * td.nodeCount + 1) := by
  have h := stored_arithmetic a valid f fit (2^B) hw k v mem
  exact ⟨h.1.trans_lt (scaled_power _ _),fun i => (h.2 i).1.trans_lt (history_power _ _)⟩

theorem join_accumulator (a : Input V) (valid : (NiceTD.join l r).SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag l.bag f) (B : ℕ)
    (hw : ∀ e ∈ (NiceTD.join l r).introEdges, (a.weight e).natAbs ≤ 2^B)
    (k j : State (t+1)) (p q : Value Poly)
    (left : (k,p) ∈ table (compile Polynomial.X (schedule a l f)))
    (right : (j,q) ∈ table (compile Polynomial.X (schedule a r f)))
    (indices : List (ℕ × ℕ)) :
    (dot p.2 q.2 indices).natAbs <
      2^(Nat.log 2 indices.length + 1 + branchBits (t+1) * (l.nodeCount + r.nodeCount)) := by
  have other : InjectiveOnBag r.bag f := by rw [← valid.1]; exact fit
  have hl := stored_arithmetic a valid.2.2.2.1 f fit (2^B)
    (fun e he => hw e (Finset.mem_union_left _ he)) k p left
  have hr := stored_arithmetic a valid.2.2.2.2 f other (2^B)
    (fun e he => hw e (Finset.mem_union_right _ he)) j q right
  have bound := dot_bound p.2 q.2 _ _ (fun i => (hl.2 i).1) (fun i => (hr.2 i).1) indices
  rw [← pow_add] at bound
  refine bound.trans_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (scaled_power _ _))
  rw [pow_mul]
  exact Nat.pow_le_pow_left (branch_power _) _

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.branch_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scaled_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.dot_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.stored_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_accumulator
