import URMPartition

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {w : Sym2 V → ℤ} {p : Bundle (t+1)}

/-- Comparing the coefficient at the first exponent suffices even if
the two projection signs differ. -/
theorem same_degree {i j d k : ℕ}
    (eq : (-1 : Poly)^i * (-Polynomial.X)^d = (-1 : Poly)^j * (-Polynomial.X)^k) :
    d = k := by
  by_contra ne
  have e := congrArg (fun q : Poly => q.coeff d) eq
  rcases mono_sign i d with l|l <;> rcases mono_sign j k with r|r <;>
    rw [l,r] at e <;> simp [Polynomial.coeff_X_pow,ne,Ne.symm ne] at e

/-- A forced program has a specific matching even at an internal node.
Read both the covered slots and the literal unsigned degree from it. -/
theorem forced_selection (h : td.SubtreeValid G t) (f : V → Fin (t+1))
    (fit : InjectiveOnBag td.bag f)
    (hp : p ∈ Bundle.expand (schedule (fixedInput w M) td f)) :
    Selection G (fixedInput w M) (Polynomial.X : Poly) td f (Bundle.read Polynomial.X p)
      (M ∩ td.introEdges) ∧ p.degree = (M ∩ td.introEdges).card := by
  obtain ⟨N,s⟩ := bundle_selection h f fit (Polynomial.X : Poly) hp
  have eq : N = M ∩ td.introEdges := by
    refine Subset.antisymm (subset_inter s.allowed s.inside) ?_
    intro i hi
    exact s.required i (mem_inter.mp hi).2 (mem_inter.mp hi).1
  subst N
  refine ⟨s,?_⟩
  obtain ⟨i,hi⟩ := ((Bundle.expansion (Polynomial.X : Poly) _).1 p hp).2
  obtain ⟨j,hj⟩ := s.factor
  simp only [Bundle.read,hi,Int.cast_pow,Int.cast_neg,Int.cast_one] at hj
  exact same_degree hj

theorem forced_root (h : td.RootValid G t) (hm : IsMatching G M)
    (hp : p ∈ fixedRuns td t w M) :
    p.weight = signedWeight w M ∧ p.degree = M.card := by
  have sub : M ⊆ td.introEdges := by
    intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 _ he
  obtain ⟨s,d⟩ := forced_selection h.1 _ (root_fits h) hp
  rw [inter_eq_left.mpr sub] at s d
  exact ⟨s.score,d⟩

/-- Transfer a position through the partition with the *same forced
selection*, including its per-history polynomial and all coverage bits. -/
theorem history_forced (h : td.RootValid G t) {a : Input V}
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {q} (hq : q ∈ expanded a t td) :
    ∃ N ∈ maskedFamily G a, q ∈ expanded (fixedInput a.weight N) t td ∧
      Selection G a Polynomial.X td (fun _ => 0) q N := by
  obtain ⟨N,hn,mem⟩ := List.mem_flatMap.mp ((partition_histories h req).mem_iff.mp hq)
  have member := mem_toList.mp hn
  obtain ⟨_,lo,hi⟩ := masked_mem.mp member
  obtain ⟨K,s⟩ := history_selection (fixedInput a.weight N) (Polynomial.X : Poly)
    h.1 _ (root_fits h) q mem
  have eq : K = N := by
    refine Subset.antisymm s.allowed ?_
    intro e he
    apply s.required e _ he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact (masked_mem.mp member).1.1 e he
  subst K
  exact ⟨N,member,mem,s.matched,s.inside,hi,fun _ _ he => lo he,s.bits,s.score,s.factor⟩

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.same_degree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_selection
#print axioms URMForestLift.Reduction.Summary.Bits.Program.forced_root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_forced
