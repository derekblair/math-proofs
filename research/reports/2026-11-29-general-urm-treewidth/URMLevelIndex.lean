import URMLevelSolver
import URMIndex

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth URMUnrank
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td : NiceTD V} {a : Input V} {w : ℤ}

def restrictInput (a : Input V) (Q D : Finset (Sym2 V)) : Input V :=
  ⟨a.required ∪ Q,a.allowed ∩ D,a.weight⟩

def bySize (S : Finset (Finset (Sym2 V))) : Option ℕ → Finset (Finset (Sym2 V))
  | none => S
  | some i => S.filter fun M => M.card = i

noncomputable def readSize (P : Poly) : Option ℕ → ℕ
  | none => (P.eval 1).toNat
  | some i => (P.coeff i).toNat

/-- Keep the original score fixed during every query. An impossible
requirement can be detected on the supplied edge list before solving. -/
noncomputable def tableCount (a : Input V) (t : ℕ) (td : NiceTD V) (w : ℤ)
    (size : Option ℕ) (Q D : Finset (Sym2 V)) : ℕ :=
  let b := restrictInput a Q D
  if b.required ⊆ td.introEdges then
    match solve (Polynomial.X : Poly) (instructions b t td) with
    | none => 0
    | some v => if v.1 = w then readSize v.2 size else 0
  else 0

open scoped Classical

theorem restricted_at (G : SimpleGraph V) (a : Input V) (w : ℤ) (Q D : Finset (Sym2 V)) :
    uniqueAt G (restrictInput a Q D) w = fiber (uniqueAt G a w) Q D := by
  ext M
  have mem (b : Input V) : M ∈ uniqueAt G b w ↔
      (M ∈ (univ.filter fun N => IsMatching G N ∧ signedWeight b.weight N = w) ∧
        b.required ⊆ M ∧ M ⊆ b.allowed) ∧ IsUniquelyRestricted G M := by
    rw [uniqueAt,candidatesAt,fiber,mem_filter,mem_filter]
  rw [fiber,mem_filter,mem,mem]
  constructor
  · rintro ⟨⟨obj,lo,hi⟩,hu⟩
    exact ⟨⟨⟨obj,fun _ h => lo (mem_union_left _ h),
      fun _ h => (mem_inter.mp (hi h)).1⟩,hu⟩,
      fun _ h => lo (mem_union_right _ h),fun _ h => (mem_inter.mp (hi h)).2⟩
  · rintro ⟨⟨⟨obj,lo,hi⟩,hu⟩,q,d⟩
    exact ⟨⟨obj,union_subset lo q,fun _ h => mem_inter.mpr ⟨hi h,d h⟩⟩,hu⟩

omit [Fintype V] in
theorem restricted_size (S : Finset (Finset (Sym2 V))) (k : Option ℕ) (Q D : Finset (Sym2 V)) :
    fiber (bySize S k) Q D = bySize (fiber S Q D) k := by
  cases k with
  | none => rfl
  | some i =>
    ext M
    simp only [bySize,fiber,mem_filter]
    tauto

theorem readSize_eq (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) {v}
    (run : solve (Polynomial.X : Poly) (instructions a t td) = some v) (k : Option ℕ) :
    readSize v.2 k = (bySize (uniqueAt G a v.1) k).card := by
  have coeff := ((solve_histogram h req).2 v run).2.2
  cases k with
  | some i => simp [readSize,bySize,coeff i]
  | none =>
    have eq : v.2 = polynomialAt td G a v.1 :=
      Polynomial.ext (fun i => (coeff i).trans (polynomial_coeff h a _ i).symm)
    rw [readSize,eq,polynomial_eq h,Polynomial.eval_finsetSum]
    simp [bySize,Polynomial.eval_pow,Polynomial.eval_X]

theorem tableCount_card (h : td.RootValid G t)
    (top : ∀ z, (uniqueAt G a z).Nonempty → z ≤ w) (k : Option ℕ)
    (Q D : Finset (Sym2 V)) :
    tableCount a t td w k Q D = (fiber (bySize (uniqueAt G a w) k) Q D).card := by
  rw [restricted_size,← restricted_at]
  let b := restrictInput a Q D
  have below (z) (hz : (uniqueAt G b z).Nonempty) : z ≤ w := by
    unfold b at hz
    rw [restricted_at] at hz
    obtain ⟨M,hM⟩ := hz
    exact top z ⟨M,(mem_filter.mp hM).1⟩
  have zero (no : ¬ (uniqueAt G b w).Nonempty) : (bySize (uniqueAt G b w) k).card = 0 := by
    rw [not_nonempty_iff_eq_empty.mp no]
    cases k <;> simp [bySize]
  change tableCount a t td w k Q D = (bySize (uniqueAt G b w) k).card
  simp only [tableCount]
  by_cases sub : b.required ⊆ td.introEdges
  · have req : (↑b.required : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [← h.2.2]
      exact fun _ he => sub he
    rw [ite_eq_left sub]
    obtain ⟨absent,found⟩ := solve_histogram h req
    cases run : solve (Polynomial.X : Poly) (instructions b t td) with
    | none => exact (zero (absent.mp run w)).symm
    | some v =>
      obtain ⟨hit,bound,_⟩ := found v run
      by_cases eq : v.1 = w
      · subst w
        simpa using readSize_eq h req run k
      · have no := fun hw => eq (le_antisymm (below _ hit) (bound w hw))
        simp [eq,zero no]
  · rw [ite_eq_right sub]
    symm
    apply zero
    rintro ⟨M,hM⟩
    obtain ⟨cand,_⟩ := mem_filter.mp hM
    obtain ⟨obj,lo,_⟩ := mem_filter.mp cand
    have hm := (mem_filter.mp obj).2.1
    apply sub
    intro e he
    change e ∈ (↑td.introEdges : Set (Sym2 V))
    rw [h.2.2]
    exact hm.1 e (lo he)

/-- The original optimum supplies the common upper bound. Index and
unrank use the numbered table for every exclusion probe. -/
theorem table_indices (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) {v}
    (run : solve (Polynomial.X : Poly) (instructions a t td) = some v)
    (k : Option ℕ) (es : List (Sym2 V)) (Q D : Finset (Sym2 V))
    (ha : D ⊆ Q ∪ es.toFinset) :
    let count := tableCount a t td v.1 k
    let S := bySize (uniqueAt G a v.1) k
    Set.BijOn (unrank count es Q D) ↑(range (count Q D)) ↑(fiber S Q D) ∧
      (∀ i < count Q D, indexOf count es Q D (unrank count es Q D i) = i) ∧
      ∀ M ∈ fiber S Q D, indexOf count es Q D M < count Q D ∧
        unrank count es Q D (indexOf count es Q D M) = M := by
  have hc := tableCount_card h ((solve_histogram h req).2 v run).2.1 k
  exact ⟨bijection hc es Q D ha,indexOf_unrank hc es Q D ha,indexOf_spec hc es Q D ha⟩

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.restricted_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.restricted_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.readSize_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.tableCount_card
#print axioms URMForestLift.Reduction.Summary.Bits.Program.table_indices
