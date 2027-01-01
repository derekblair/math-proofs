import URMRadixSolve
import URMLevelIndex

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix
open URMTreewidth URMUnrank Finset

def field (m : ℕ) (x : Word m) (i : ℕ) :=
  if i ≤ m then x.val / (base m)^i % base m else 0

def read (m : ℕ) (x : Word m) : Option ℕ → ℕ
  | some i => field m x i
  | none => ∑ i ∈ range (m+1), field m x i

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {a : Input V} {t : ℕ} {w : ℤ}

def count (a : Input V) (t : ℕ) (td : NiceTD V) (w : ℤ)
    (size : Option ℕ) (Q D : Finset (Sym2 V)) : ℕ :=
  let b := restrictInput a Q D
  if b.required ⊆ td.introEdges then
    match packed b t td with
    | none => 0
    | some v => if v.1 = w then read td.introEdges.card v.2 size else 0
  else 0

theorem read_eq (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {v} (run : packed a t td = some v) (k : Option ℕ) :
    read td.introEdges.card v.2 k = (bySize (uniqueAt G a v.1) k).card := by
  let S := uniqueAt G a v.1
  let m := td.introEdges.card
  have size : ∀ M ∈ S, M.card ≤ m := (family h a v.1).2
  have digits (i) : field m v.2 i = (S.filter (fun M => M.card = i)).card := by
    rw [field]
    split
    · exact ((histogram h req).2 v run).2.2 i
    next big =>
      have empty : S.filter (fun M => M.card = i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro M hM
        obtain ⟨mem,eq⟩ := mem_filter.mp hM
        exact big (eq ▸ size M mem)
      rw [empty,card_empty]
  cases k with
  | some i => exact digits i
  | none =>
    change (∑ i ∈ range (m+1), field m v.2 i) = S.card
    have as_sum (i) : field m v.2 i = ∑ M ∈ S, if M.card = i then 1 else 0 := by
      rw [digits,← sum_filter]; simp
    simp only [as_sum]
    rw [sum_comm]
    calc
      _ = ∑ _M ∈ S, 1 := by
        refine sum_congr rfl fun M hm => ?_
        have mem : M.card ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (size M hm))
        simp [mem]
      _ = _ := by simp

/-- Intersect masks before solving. Only the initial score is carried
between calls. The returned counts include the empty graph case. -/
theorem count_eq (h : td.RootValid G t) (a : Input V) (w : ℤ) (k : Option ℕ) :
    count a t td w k = tableCount a t td w k := by
  funext Q D
  let b := restrictInput a Q D
  by_cases sub : b.required ⊆ td.introEdges
  · have req : (↑b.required : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [← h.2.2]
      exact fun _ he => sub he
    dsimp only [count,tableCount]
    rw [if_pos sub,if_pos sub]
    cases hp : solve (Polynomial.X : Poly) (instructions b t td) with
    | none =>
      have no : packed b t td = none := by rw [packed_eq,hp] <;> rfl
      rw [no] <;> rfl
    | some p =>
      let v := URMChoice.changeValue (specialize td.introEdges.card) p
      have hv : packed b t td = some v := by rw [packed_eq,hp] <;> rfl
      have eq : read td.introEdges.card v.2 k = readSize p.2 k :=
        (read_eq h req hv k).trans (readSize_eq h req hp k).symm
      rw [hv]
      change (if p.1 = w then read td.introEdges.card v.2 k else 0) = _
      rw [eq] <;> rfl
  · dsimp only [count,tableCount]
    rw [if_neg sub,if_neg sub]

theorem indices (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {v} (run : packed a t td = some v) (k : Option ℕ) (es : List (Sym2 V))
    (Q D : Finset (Sym2 V)) (ha : D ⊆ Q ∪ es.toFinset) :
    let c := count a t td v.1 k
    let S := bySize (uniqueAt G a v.1) k
    Set.BijOn (unrank c es Q D) ↑(range (c Q D)) ↑(fiber S Q D) ∧
      (∀ i < c Q D, indexOf c es Q D (unrank c es Q D i) = i) ∧
      ∀ M ∈ fiber S Q D, indexOf c es Q D M < c Q D ∧
        unrank c es Q D (indexOf c es Q D M) = M := by
  have hc := tableCount_card h ((histogram h req).2 v run).2.1 k
  rw [← count_eq h a v.1 k] at hc
  exact ⟨bijection hc es Q D ha,indexOf_unrank hc es Q D ha,indexOf_spec hc es Q D ha⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.count_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.indices
