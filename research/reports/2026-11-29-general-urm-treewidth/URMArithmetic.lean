import URMHistory
import URMHistorySize

namespace URMChoice
variable {K R : Type} [CommRing R] [DecidableEq K]

theorem probe_missing (k : K) (xs : Rows K R) (h : k ∉ xs.map Prod.fst) :
    eval (probe k) xs = none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨j,v⟩ := y
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [eval_cons,if_neg (Ne.symm h.1),ih h.2] <;> rfl

theorem probe_stored (k : K) (v : Value R) (xs : Rows K R)
    (distinct : (xs.map Prod.fst).Nodup) (mem : (k,v) ∈ xs) :
    eval (probe k) xs = some v := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨j,w⟩ := y
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq|later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [eval_cons,if_pos rfl,probe_missing _ _ distinct.1,plus_none]
    · have ne : j ≠ k := by
        rintro rfl
        exact distinct.1 (List.mem_map.mpr ⟨_,later,rfl⟩)
      rw [eval_cons,if_neg ne,ih distinct.2 later] <;> rfl

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMChoice
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V}

/-- Magnitude of a sum of distinct input weights, including signed
weights. This uses the original objective, not the bonus objective. -/
theorem weight_bound (w : Sym2 V → ℤ) (M : Finset (Sym2 V)) (L : ℕ)
    (h : ∀ e ∈ M, (w e).natAbs ≤ L) : (signedWeight w M).natAbs ≤ M.card * L := by
  unfold signedWeight
  induction M using Finset.induction_on with
  | empty => simp
  | @insert e M fresh ih =>
    rw [sum_insert fresh,card_insert_of_notMem fresh,add_mul,one_mul,add_comm (M.card * L)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h e (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi))))

abbrev Poly := Polynomial ℤ

theorem mono_sign (h m : ℕ) :
    (-1 : Poly)^h * (-Polynomial.X)^m = (Polynomial.X : Poly)^m ∨
    (-1 : Poly)^h * (-Polynomial.X)^m = -(Polynomial.X : Poly)^m := by
  have unit (i : ℕ) : (-1 : Poly)^i = 1 ∨ (-1 : Poly)^i = -1 := by
    induction i with
    | zero => exact .inl (pow_zero _)
    | succ i ih =>
      rw [pow_succ]
      rcases ih with e|e <;> simp [e]
  rw [show -(Polynomial.X : Poly) = (-1 : Poly) * Polynomial.X by simp,
    mul_pow,← mul_assoc,← pow_add]
  rcases unit (h+m) with e|e <;> simp [e]

/-- An envelope for one coefficient of a partial sum. It applies to
any choice of terms, without using cancellation or optimality. -/
def Envelope (n i count : ℕ) (p : Poly) :=
  (p.coeff i).natAbs ≤ count ∧ (n < 2*i → p.coeff i = 0)

theorem mono_envelope (n i m h : ℕ) (size : 2*m ≤ n) :
    Envelope n i 1 ((-1 : Poly)^h * (-Polynomial.X)^m) := by
  by_cases hi : i = m
  · subst i
    rcases mono_sign h m with eq|eq <;> rw [eq] <;>
      simp [Envelope,Polynomial.coeff_X_pow,not_lt.mpr size]
  · rcases mono_sign h m with eq|eq <;> rw [eq] <;>
      simp [Envelope,Polynomial.coeff_X_pow,hi,Ne.symm hi]

theorem sum_envelope {A : Type} (n i : ℕ) (xs : List A) (f : A → Poly)
    (h : ∀ x ∈ xs, Envelope n i 1 (f x)) : Envelope n i xs.length (xs.map f).sum := by
  induction xs with
  | nil => simp [Envelope]
  | cons y ys ih =>
    have head := h y (by simp)
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Envelope,Polynomial.coeff_add]
    constructor
    · rw [Nat.add_comm ys.length]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add head.1 tail.1)
    · intro gt
      rw [head.2 gt,tail.2 gt,add_zero]

theorem history_envelope (a : Input V) (valid : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f)
    (term : State (t+1) × Value Poly → Poly) (signed : ∀ p, term p = 0 ∨ term p = p.2.2)
    (i : ℕ) :
    Envelope (Fintype.card V) i (branches (t+1)^td.nodeCount)
      ((histories (compile Polynomial.X (schedule a td f))).map term).sum := by
  have each : ∀ p ∈ histories (compile (Polynomial.X : Poly) (schedule a td f)),
      Envelope (Fintype.card V) i 1 (term p) := by
    intro p hp
    rcases signed p with zero|keep
    · simp [zero,Envelope]
    obtain ⟨M,hM⟩ := history_selection a _ valid f fit p hp
    obtain ⟨j,eq⟩ := hM.factor
    rw [keep,eq]
    exact mono_envelope _ _ _ _ (hM.matched.card_satVerts.symm.le.trans (card_le_univ _))
  have hs := sum_envelope _ _ _ _ each
  have bound := history_length (Polynomial.X : Poly) (schedule a td f)
  rw [schedule_nodes] at bound
  exact ⟨hs.1.trans bound,hs.2⟩

/-- Stored entries at *every* scheduled subtree, including those of zero
mass. Neither the integer bit bound nor the degree bound presupposes
that the computed coefficient counts uniquely restricted matchings. -/
theorem stored_arithmetic (a : Input V) (valid : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) (L : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ L)
    (k : State (t+1)) (v : Value Poly)
    (mem : (k,v) ∈ table (compile Polynomial.X (schedule a td f))) :
    v.1.natAbs ≤ td.introEdges.card * L ∧
    ∀ i, Envelope (Fintype.card V) i (branches (t+1)^td.nodeCount) v.2 := by
  let plan := compile (Polynomial.X : Poly) (schedule a td f)
  have hv := probe_stored k v (table plan) (table_distinct plan) mem
  obtain ⟨⟨p,hp,_,eq⟩,_,mass⟩ := (readout k plan).2 v hv
  obtain ⟨M,hM⟩ := history_selection a _ valid f fit p hp
  constructor
  · rw [← eq,hM.score]
    exact (weight_bound a.weight M L (fun e he => hw e (hM.inside he))).trans
      (Nat.mul_le_mul_right _ (card_le_card hM.inside))
  · intro i
    rw [mass]
    refine history_envelope a valid f fit
      (fun p => if p.1 = k then atWeight p.2 v.1 else 0) ?_ i
    intro y
    by_cases keyEq : y.1 = k <;> by_cases scoreEq : y.2.1 = v.1 <;>
      simp [keyEq,scoreEq,atWeight]

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.probe_missing
#print axioms URMChoice.probe_stored
#print axioms URMForestLift.Reduction.Summary.Bits.Program.weight_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.mono_sign
#print axioms URMForestLift.Reduction.Summary.Bits.Program.mono_envelope
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sum_envelope
#print axioms URMForestLift.Reduction.Summary.Bits.Program.history_envelope
#print axioms URMForestLift.Reduction.Summary.Bits.Program.stored_arithmetic
