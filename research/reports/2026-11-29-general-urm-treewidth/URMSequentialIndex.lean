import URMSequentialWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
def mapReads (n m r len : ℕ) := readCost n m r + len*queryReads n m r
def mapWrites (n m r len : ℕ) := writeCost n m r + len*queryWrites n m r

variable {n m : ℕ}

def withCosts (u : Indexer m) (a b : ℕ) : Maps m :=
  ⟨fun i => ⟨u.down i,a,b⟩,fun x => ⟨u.up x,a,b⟩⟩

theorem maps_spec (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m)
    (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m) :
    maps n m r (List.ofFn t) (frames (socketLayout n) b) k es q d =
      withCosts (indexing n m r t ((bankLayout n m).write b) k es q d)
        (mapReads n m r es.length) (mapWrites n m r es.length) := by
  let y := evalBits n m r t ((bankLayout n m).write b)
  have cost := query_prices r t b y.value.data.objective k
  unfold y at cost
  simp only [maps,evaluate_exact,target,down_spec cost,up_spec cost,start,
    withCosts,indexing,navigate,mapReads,mapWrites]

theorem maps_project (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m)
    (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m) :
    (maps n m r (List.ofFn t) (frames (socketLayout n) b) k es q d).project =
      indexing n m r t ((bankLayout n m).write b) k es q d := by
  rw [maps_spec] <;> rfl

def Costs {α : Type} (n m r len extra : ℕ) (v : Measured α) : Prop :=
  v.out.gates = mapPrice n m r len extra ∧
  v.reads = mapReads n m r len ∧ v.writes = mapWrites n m r len

/-- These prices do not depend on feasibility or the supplied index.
The extra bank read and write occur only at conditioned calls. -/
theorem maps_cost (r : ℕ) (t : Bus (tapeBits n m r)) (b : Bank n m)
    (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m) :
    let u := maps n m r (List.ofFn t) (frames (socketLayout n) b) k es q d
    (∀ i, Costs n m r es.length 9 (u.unrank i)) ∧
    (∀ x, Costs n m r es.length 6 (u.rank x)) := by
  intro u
  unfold u
  rw [maps_spec]
  obtain ⟨lo,hi⟩ := indexing_gates n m r t ((bankLayout n m).write b) k es q d
  exact ⟨fun i => ⟨lo i,rfl,rfl⟩,fun x => ⟨hi x,rfl,rfl⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.maps_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.maps_project
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.maps_cost
