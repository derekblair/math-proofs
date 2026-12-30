import URMPostorderGenerate

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth URMChoice

/-- A root position contributes one signed unit in the degree of its
matching. Requirements outside the graph have no instruction. -/
theorem root_monomial {V : Type} [inst : DecidableEq V] [Fintype V]
    (ord : LinearOrder V) {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}
    (a : Input V) (valid : td.RootValid G t) {p : Entry (t+1)}
    (hp : p ∈ histories (compile (Polynomial.X : Poly) (instructions a t td))) :
    ∃ M, IsMatching G M ∧ (∀ e ∈ a.required, e ∈ G.edgeSet → e ∈ M) ∧
      M ⊆ a.allowed ∧ signedWeight a.weight M = p.2.1 ∧
      (p.2.2 = (Polynomial.X : Poly)^M.card ∨ p.2.2 = -(Polynomial.X : Poly)^M.card) := by
  let := ord
  cases Subsingleton.elim inst ord.toDecidableEq
  obtain ⟨M,h⟩ := history_selection a (Polynomial.X : Poly) valid.1 _ (root_fits valid) p hp
  obtain ⟨j,eq⟩ := h.factor
  refine ⟨M,h.matched,?_,h.allowed,h.score.symm,?_⟩
  · intro e he hg
    apply h.required e _ he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [valid.2.2]
    exact hg
  · rw [eq]
    exact mono_sign j M.card

/-- Count positions with a specified signed contribution. Repetitions
of the same row occupy separate positions. -/
noncomputable def signCount {b : ℕ} (xs : File b) (w : ℤ) (i : ℕ) (v : ℤ) : ℕ :=
  (xs.filter fun p => decide ((atWeight p.2 w).coeff i = v)).length

theorem signed_difference {b : ℕ} (xs : File b) (w : ℤ) (i : ℕ)
    (unit : ∀ p ∈ xs, (atWeight p.2 w).coeff i = 0 ∨
      (atWeight p.2 w).coeff i = 1 ∨ (atWeight p.2 w).coeff i = -1) :
    (xs.map fun p => atWeight p.2 w).sum.coeff i =
      (signCount xs w i 1 : ℤ) - (signCount xs w i (-1) : ℤ) := by
  induction xs with
  | nil => simp [signCount]
  | cons p ps ih =>
    have tail := ih (fun q hq => unit q (List.mem_cons_of_mem _ hq))
    rw [List.map_cons,List.sum_cons,Polynomial.coeff_add,tail]
    rcases unit p (by simp) with e|e|e <;> simp [signCount,List.filter_cons,e] <;> omega

variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}
    {z : Answer} {w : ℤ} {c : ℕ → ℤ}

theorem root_term (h : Admissible s G a) {p : Entry (s.t+1)}
    (hp : p ∈ histories (compile (Polynomial.X : Poly) (instructions a s.t s.td)))
    (w : ℤ) (i : ℕ) :
    (atWeight p.2 w).coeff i = 0 ∨
      ((atWeight p.2 w).coeff i = 1 ∨ (atWeight p.2 w).coeff i = -1) ∧
      ∃ M, IsMatching G M ∧ (∀ e ∈ a.required, e ∈ G.edgeSet → e ∈ M) ∧
        M ⊆ a.allowed ∧ signedWeight a.weight M = w ∧ M.card = i := by
  obtain ⟨M,hm,req,allow,score,sign⟩ :=
    root_monomial (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective) a h.valid hp
  by_cases hw : p.2.1 = w
  · by_cases hi : M.card = i
    · refine .inr ⟨?_,M,hm,req,allow,score.trans hw,hi⟩
      rcases sign with e|e <;> simp [atWeight,hw,e,Polynomial.coeff_X_pow,hi]
    · left
      rcases sign with e|e <;> simp [atWeight,hw,e,Polynomial.coeff_X_pow,hi,Ne.symm hi]
  · exact .inl (by simp [atWeight,hw])

/-- The decoded coefficient is a difference of two unsigned history
counts. The signs can cancel at a present optimum. -/
theorem Histories.difference (hist : Histories s G a z) (h : Admissible s G a)
    (present : z = some (w,c)) (i : ℕ) :
    let xs := histories (compile (Polynomial.X : Poly) (instructions a s.t s.td))
    c i = (signCount xs w i 1 : ℤ) - (signCount xs w i (-1) : ℤ) := by
  intro xs
  refine ((hist.2 w c present).2.2.1 i).trans (signed_difference xs w i ?_)
  intro p hp
  exact (root_term h hp w i).imp id And.left

/-- A nonzero coefficient witnesses the exact cardinality as well
as the reported weight, with both masks enforced on graph edges. -/
theorem Histories.support (hist : Histories s G a z) (h : Admissible s G a)
    (req : (↑a.required : Set (Sym2 (BitVec s.p))) ⊆ G.edgeSet)
    (present : z = some (w,c)) {i : ℕ} (nz : c i ≠ 0) :
    ∃ M, IsMatching G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧
      signedWeight a.weight M = w ∧ M.card = i := by
  let xs := histories (compile (Polynomial.X : Poly) (instructions a s.t s.td))
  by_contra miss
  have zero (p : Entry (s.t+1)) (hp : p ∈ xs) : (atWeight p.2 w).coeff i = 0 := by
    rcases root_term h hp w i with e|⟨_,M,hm,lo,hi,score,size⟩
    · exact e
    · exact (miss ⟨M,hm,fun e he => lo e he (req he),hi,score,size⟩).elim
  have none (v : ℤ) (hv : v ≠ 0) : signCount xs w i v = 0 := by
    unfold signCount
    refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr ?_)
    intro p hp
    simp [zero p hp,Ne.symm hv]
  apply nz
  exact (hist.difference h present i).trans (by rw [none 1 (by decide),none (-1) (by decide),sub_self])

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.root_monomial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.signCount
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.signed_difference
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.root_term
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Histories.difference
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Histories.support
