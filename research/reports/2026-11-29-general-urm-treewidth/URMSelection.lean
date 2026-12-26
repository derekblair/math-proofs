import URMCoverage
import MathProofs.URMTreewidth.SignedOptimizer

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMChoice
variable {V R : Type} [LinearOrder V] [Fintype V] [CommRing R] {t : ℕ}
    {G : SimpleGraph V} {a : Input V} {X : R} {f : V → Fin (t+1)}
    {l r c : NiceTD V} {M N : Finset (Sym2 V)}
    {p q z : State (t+1) × Value R}

/-- The discrete projection of one history. Only required edges already
introduced in this piece are due. The exponent h records a sign, without
yet identifying it with a dimension of a rank fiber. -/
structure Selection (G : SimpleGraph V) (a : Input V) (X : R)
    (c : NiceTD V) (f : V → Fin (t+1)) (p : State (t+1) × Value R)
    (M : Finset (Sym2 V)) : Prop where
  matched : IsMatching G M
  inside : M ⊆ c.introEdges
  allowed : M ⊆ a.allowed
  required : ∀ e ∈ c.introEdges, e ∈ a.required → e ∈ M
  bits : Covers c.bag f M (coverage p.1)
  score : p.2.1 = signedWeight a.weight M
  factor : ∃ h : ℕ, p.2.2 = (-1 : R)^h * (-X)^M.card

theorem Selection.empty (G : SimpleGraph V) (a : Input V) (X : R) (f : V → Fin (t+1)) :
    Selection G a X .leaf f (key (initial (t+1)),0,1) ∅ := by
  refine ⟨IsMatching.empty G,empty_subset _,empty_subset _,?_,?_,?_,0,?_⟩
  · simp [NiceTD.introEdges]
  · simp [Covers,NiceTD.bag,key_cover,initial]
  · simp [signedWeight]
  · simp

theorem Selection.pass_sign (h : Selection G a X c f p M) {d : Fin (t+1) → Bool}
    (step : Contribution z d 0 1) :
    ∃ i : ℕ, (times p.2 z.2).2 = (-1 : R)^i * (-X)^M.card := by
  obtain ⟨j,hj⟩ := h.factor
  obtain ⟨k,hk⟩ := step.factor
  refine ⟨j+k,?_⟩
  simp only [times,hj,hk,pow_add]
  ring

theorem Selection.add {x : V} (h : Selection G a X c f p M)
    (valid : (NiceTD.introV x c).SubtreeValid G t)
    (step : Contribution z (coverage p.1) 0 1) :
    Selection G a X (.introV x c) f (z.1,times p.2 z.2) M := by
  refine ⟨h.matched,h.inside,h.allowed,h.required,?_,?_,?_⟩
  · rw [step.bits]
    exact h.bits.add (fun mem => valid.1 (saturated_inside valid.2.2 h.inside mem))
  · simp only [times,h.score,step.score,add_zero]
  · exact h.pass_sign step

theorem Selection.drop {x : V} {g : V → Fin (t+1)} (h : Selection G a X c g p M)
    (fit : InjectiveOnBag c.bag g) (hx : x ∈ c.bag) (same : ∀ y ∈ c.bag.erase x, g y = f y)
    (step : Contribution z (Forget.clear (g x) (coverage p.1)) 0 1) :
    Selection G a X (.forgetV x c) f (z.1,times p.2 z.2) M := by
  refine ⟨h.matched,h.inside,h.allowed,h.required,?_,?_,?_⟩
  · rw [step.bits]
    exact h.bits.drop fit hx same
  · simp only [times,h.score,step.score,add_zero]
  · exact h.pass_sign step

theorem Selection.skip {x y : V} (h : Selection G a X c f p M)
    (free : s(x,y) ∉ a.required) (step : Contribution z (coverage p.1) 0 1) :
    Selection G a X (.introE x y c) f (z.1,times p.2 z.2) M := by
  refine ⟨h.matched,h.inside.trans (subset_insert _ _),h.allowed,?_,?_,?_,?_⟩
  · intro i hi req
    rcases mem_insert.mp hi with rfl|old
    · exact (free req).elim
    · exact h.required _ old req
  · rw [step.bits]
    exact h.bits
  · simp only [times,h.score,step.score,add_zero]
  · exact h.pass_sign step

theorem Selection.choose {x y : V} (h : Selection G a X c f p M)
    (valid : (NiceTD.introE x y c).SubtreeValid G t) (fit : InjectiveOnBag c.bag f)
    (allow : s(x,y) ∈ a.allowed)
    (hx : coverage p.1 (f x) = false) (hy : coverage p.1 (f y) = false)
    (step : Contribution z (Edge.covered p.1.2.2 (f x) (f y) true) (a.weight s(x,y)) (-X)) :
    Selection G a X (.introE x y c) f (z.1,times p.2 z.2) (insert s(x,y) M) := by
  have free : x ∉ satVerts M := fun hit =>
    Bool.false_ne_true (hx.symm.trans ((h.bits.at_vertex fit valid.2.1).mpr hit))
  have other : y ∉ satVerts M := fun hit =>
    Bool.false_ne_true (hy.symm.trans ((h.bits.at_vertex fit valid.2.2.1).mpr hit))
  have fresh : s(x,y) ∉ M := fun hit => valid.2.2.2.1 (h.inside hit)
  refine ⟨matching_insert valid.1 h.matched free other,insert_subset_insert _ h.inside,
    insert_subset allow h.allowed,?_,?_,?_,?_⟩
  · intro i hi req
    rcases mem_insert.mp hi with rfl|old
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (h.required _ old req)
  · rw [step.bits]
    exact Covers.choose p.1 h.bits valid.2.1 valid.2.2.1
  · simp only [times,h.score,step.score,signedWeight,sum_insert fresh,add_comm]
  · obtain ⟨j,hj⟩ := h.factor
    obtain ⟨k,hk⟩ := step.factor
    refine ⟨j+k,?_⟩
    simp only [times,hj,hk,card_insert_of_notMem fresh,pow_add,pow_one]
    ring

theorem Selection.merge (left : Selection G a X l f p M) (right : Selection G a X r f q N)
    (valid : (NiceTD.join l r).SubtreeValid G t) (fit : InjectiveOnBag l.bag f)
    (test : ∀ i, coverage p.1 i = true → coverage q.1 i = false)
    (step : Contribution z (fun i => coverage p.1 i || coverage q.1 i) 0 1) :
    Selection G a X (.join l r) f (z.1,times p.2 (times q.2 z.2)) (M ∪ N) := by
  have dis := separated valid fit left.inside right.inside left.bits right.bits test
  have apart : Disjoint M N := valid.2.2.1.mono left.inside right.inside
  refine ⟨left.matched.union right.matched dis,union_subset_union left.inside right.inside,
    union_subset left.allowed right.allowed,?_,?_,?_,?_⟩
  · intro i hi req
    rcases mem_union.mp hi with old|old
    · exact mem_union_left _ (left.required _ old req)
    · exact mem_union_right _ (right.required _ old req)
  · rw [step.bits]
    have hr := right.bits
    rw [← valid.1] at hr
    exact left.bits.merge hr
  · simp only [times,left.score,right.score,step.score,add_zero,signedWeight,sum_union apart]
  · obtain ⟨i,hi⟩ := left.factor
    obtain ⟨j,hj⟩ := right.factor
    obtain ⟨k,hk⟩ := step.factor
    refine ⟨i+j+k,?_⟩
    simp only [times,hi,hj,hk,card_union_of_disjoint apart,pow_add]
    ring

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.pass_sign
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.drop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.choose
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Selection.merge
