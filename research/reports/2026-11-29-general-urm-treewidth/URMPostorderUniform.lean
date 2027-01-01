import URMPostorderCharges
import URMActivity

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth URMChoice

abbrev Answer := Option (ℤ × (ℕ → ℤ))

def readReply (b d w : ℕ) (xs : List Bool) : Option (Answer × List Bool) :=
  ((answerCodec b d w).read xs).map fun q => (q.1.map observe,q.2)

private theorem witness {V : Type} [inst : DecidableEq V] [Fintype V]
    (ord : LinearOrder V) {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}
    (a : Input V) (valid : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) {v : Value Poly}
    (h : solve Polynomial.X (instructions a t td) = some v) :
    ∃ M, IsMatching G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧ signedWeight a.weight M = v.1 := by
  let := ord
  cases Subsingleton.elim inst ord.toDecidableEq
  exact solve_matching a _ valid req h

/-- No root-key filter remains. This specification is about numbered
histories. The matching witness asserts neither uniqueness nor a count. -/
def Histories (s : Source) (G : SimpleGraph (BitVec s.p)) (a : Input (BitVec s.p))
    (z : Answer) : Prop :=
  let xs := histories (compile (Polynomial.X : Poly) (instructions a s.t s.td))
  (z = none ↔ xs = []) ∧
  ∀ score coeff, z = some (score,coeff) →
    (∃ p ∈ xs, p.2.1 = score) ∧ (∀ p ∈ xs, p.2.1 ≤ score) ∧
    (∀ i, coeff i = (xs.map fun p : Entry (s.t+1) => atWeight p.2 score).sum.coeff i) ∧
    ((↑a.required : Set (Sym2 (BitVec s.p))) ⊆ G.edgeSet →
      ∃ M, IsMatching G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧ signedWeight a.weight M = score)

variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}

theorem answer_histories (h : Admissible s G a) :
    Histories s G a ((solve (Polynomial.X : Poly) (instructions a s.t s.td)).map exactValue) := by
  obtain ⟨absent,present⟩ := solve_all a (Polynomial.X : Poly) h.valid
  refine ⟨Option.map_eq_none_iff.trans absent,?_⟩
  intro score coeff hp
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨attained,optimal,mass⟩ := present v hv
  have val := congrArg Prod.fst eq
  have terms := congrArg Prod.snd eq
  change v.1 = score at val
  change (fun i => v.2.coeff i) = coeff at terms
  subst score coeff
  refine ⟨attained,optimal,fun i => congrArg (fun p : Poly => p.coeff i) mass,fun req => ?_⟩
  exact witness (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective) a h.valid req hv

/-- A single function on bits accepts a graph file accompanied by a
valid nice decomposition. The proof supplies the semantics of both
the program bits and the reply. Neither is an input to cold. -/
theorem uniform_solver (h : Admissible s G a) :
    let b := s.t+1
    let d := s.td.nodeCount
    let i := (sourceBits s).length
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, cold (sourceBits s ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply b d s.w (r.reply ++ tail) = some (z,tail)) ∧
      z = (solve (Polynomial.X : Poly) (instructions a s.t s.td)).map exactValue ∧
      Histories s G a z ∧
      r.reply.length = payloadBits b d s.w + 1 ∧
      r.trials ≤ 31 * (2^attemptBits b)^7 ∧ r.visits = d ∧
      r.traffic = 2*i + 4*resident b d s.w + 2*r.reply.length +
        (d*(2*cmdBits b s.w) + 4*d*Frame b d s.w) ∧
      r.total ≤ coldBound s.t i := by
  intro b d i
  obtain ⟨eq,tr,_⟩ := ideal_spec h
  obtain ⟨size,cost,visits⟩ := assemble_shape s
  refine ⟨receipt i (assemble s) (ideal s a),(ideal s a).answer.map observe,
    cold_eq h,?_,eq,eq.symm ▸ answer_histories h,(answerCodec b d s.w).fixed (ideal s a).answer,
    cost.trans (factoryLimit_power b),visits,?_,coldBound_le h⟩
  · intro tail
    simp only [b,d,readReply,receipt,Codec.roundtrip,Option.map_some]
  · simp only [b,d,receipt,size,tr]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.readReply
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.answer_histories
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.uniform_solver
