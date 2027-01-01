import URMRadixScoreValue

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
open URMChoice
variable {K : Type} {n m W U : ℕ}

abbrev WireRows (K : Type) (n m : ℕ) := List (K × Wires n m)

def loadRow (n : ℕ) (x : K × Value (Word m)) := (x.1,loadValue n x.2)

def readRow (x : K × Wires n m) := (x.1,readValue x.2)

/-- Equality preserves positions, even for repeated keys. The weight
allowance belongs to the list and can be added across a bind. -/
structure Models (W : ℕ) (xs : WireRows K n m) (ys : Rows K (Word m)) : Prop where
  same : xs.map readRow = ys
  bound : ∀ y ∈ ys, y.2.1.natAbs ≤ W

theorem Models.load (ys : Rows K (Word m)) (cap : W < 2^n)
    (h : ∀ y ∈ ys, y.2.1.natAbs ≤ W) :
    Models W (ys.map (loadRow n)) ys := by
  refine ⟨?_,h⟩
  rw [List.map_map]
  refine Eq.trans ?_ (show ys.map id = ys by simp)
  apply List.map_congr_left
  intro y hy
  exact Prod.ext rfl (load_spec n y.2 ((h y hy).trans_lt cap))

theorem Models.wire {xs : WireRows K n m} {ys : Rows K (Word m)}
    (h : Models W xs ys) (p : K × Wires n m) (hp : p ∈ xs) :
    (readValue p.2).1.natAbs ≤ W := by
  apply h.bound (readRow p)
  rw [← h.same]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

def wireExtend (x : Wires n m) (zs : WireRows K n m) : WireRows K n m :=
  zs.map fun z => (z.1,(productValue x z.2).value)

def wireBind (xs : WireRows K n m) (g : K → WireRows K n m) : WireRows K n m :=
  xs.flatMap fun p => wireExtend p.2 (g p.1)

theorem readExtend (x : Wires n m) (zs : WireRows K n m)
    (fit : ∀ z ∈ zs, ((readValue x).1 + (readValue z.2).1).natAbs < 2^n) :
    (wireExtend x zs).map readRow = URMChoice.extend (readValue x) (zs.map readRow) := by
  simp only [wireExtend,URMChoice.extend,List.map_map]
  apply List.map_congr_left
  intro z hz
  exact Prod.ext rfl (productValue_spec x z.2 (fit z hz))

theorem readBind (xs : WireRows K n m) (g : K → WireRows K n m)
    (fit : ∀ p ∈ xs, ∀ z ∈ g p.1, ((readValue p.2).1 + (readValue z.2).1).natAbs < 2^n) :
    (wireBind xs g).map readRow =
      bindRows (xs.map readRow) (fun k => (g k).map readRow) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun p hp => fit p (List.mem_cons_of_mem _ hp))
    unfold wireBind bindRows at tail ⊢
    rw [List.flatMap_cons,List.map_append,List.map_cons,List.flatMap_cons,tail,
      readExtend x.2 (g x.1) (fit x (by simp))] <;> rfl

theorem Models.bind {xs : WireRows K n m} {ys : Rows K (Word m)}
    {g : K → WireRows K n m} {f : K → Rows K (Word m)}
    (h : Models W xs ys) (step : ∀ k, Models U (g k) (f k)) (cap : W + U < 2^n) :
    Models (W+U) (wireBind xs g) (bindRows ys f) := by
  constructor
  · have eq : (fun k => (g k).map readRow) = f := funext (fun k => (step k).same)
    have fit : ∀ p ∈ xs, ∀ z ∈ g p.1,
        ((readValue p.2).1 + (readValue z.2).1).natAbs < 2^n := by
      intro p hp z hz
      exact (Int.natAbs_add_le ..).trans_lt
        ((Nat.add_le_add (h.wire p hp) ((step p.1).wire z hz)).trans_lt cap)
    exact (readBind xs g fit).trans (congrArg₂ bindRows h.same eq)
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := split_bind hp
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h.bound x hx) ((step x.1).bound y hy))

variable [DecidableEq K]

def wirePut (k : K) (x : Wires n m) : WireRows K n m → WireRows K n m
  | [] => [(k,x)]
  | (j,y) :: ys =>
    if k = j then (j,(bestValue x y).value) :: ys else (j,y) :: wirePut k x ys

def wireCollect : WireRows K n m → WireRows K n m
  | [] => []
  | (k,x) :: xs => wirePut k x (wireCollect xs)

theorem readPut (k : K) (x : Wires n m) (xs : WireRows K n m) :
    (wirePut k x xs).map readRow = put k (readValue x) (xs.map readRow) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,y⟩ := p
    by_cases h : k = j
    · simp only [wirePut,List.map_cons,readRow,put,if_pos h,bestValue_spec]
    · simp only [wirePut,List.map_cons,readRow,put,if_neg h,ih]

theorem readCollect (xs : WireRows K n m) :
    (wireCollect xs).map readRow = collect (xs.map readRow) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,y⟩ := p
    rw [wireCollect,readPut,ih,List.map_cons] <;> rfl

theorem Models.collected {xs : WireRows K n m} {ys : Rows K (Word m)}
    (h : Models W xs ys) : Models W (wireCollect xs) (collect ys) := by
  refine ⟨by rw [readCollect,h.same],?_⟩
  rintro ⟨k,v⟩ hv
  have hit := probe_stored k v (collect ys) (distinct_collect ys) hv
  obtain ⟨⟨q,hq,_,eq⟩,_⟩ := (readout k (.leaf ys)).2 v hit
  change v.1.natAbs ≤ W
  rw [← eq]
  exact h.bound q hq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Models.load
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Models.wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.readExtend
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.readBind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Models.bind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.readPut
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.readCollect
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Models.collected
