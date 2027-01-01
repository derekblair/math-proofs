import URMDenseCompact
import URMLevelOrder
import URMSequentialChecked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Assembly Sequential Cut.Census Finset
variable {V : Type} [LinearOrder V]

/-- The reference order has one position per unordered pair, with
diagonal positions included. It does not depend on the graph. -/
def ordered (E : Finset (Sym2 V)) := List.ofFn (edgeArray (numbering E))

theorem ordered_length (E : Finset (Sym2 V)) : (ordered E).length = E.card :=
  List.length_ofFn

theorem mem_ordered (E : Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ ordered E ↔ e ∈ E := by
  rw [ordered,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact (numbering E i).property
  · intro he
    obtain ⟨i,h⟩ := (numbering E).surjective ⟨e,he⟩
    exact ⟨i,congrArg Subtype.val h⟩

theorem ordered_asc (E : Finset (Sym2 V)) :
    letI : LinearOrder (Sym2 V) := LinearOrder.lift' edgeKey edgeKey_injective
    ordered E = asc E := by
  letI : LinearOrder (Sym2 V) := LinearOrder.lift' edgeKey edgeKey_injective
  unfold ordered
  apply asc_eq
  · apply List.pairwise_ofFn.mpr
    intro i j h
    exact (E.orderIsoOfFin rfl).monotone h.le
  · apply List.nodup_ofFn.mpr
    intro i j eq
    exact (numbering E).injective (Subtype.ext eq)
  · exact mem_ordered E

variable [Fintype V]

def allPairs (V : Type) [Fintype V] [LinearOrder V] : Finset (Sym2 V) :=
  (univ : Finset (V × V)).image (fun p => s(p.1,p.2))

theorem allPairs_mem (e : Sym2 V) : e ∈ allPairs V :=
  mem_image.mpr ⟨ofLex (edgeKey e),mem_univ _,edgeKey_pair e⟩

theorem allPairs_size (V : Type) [Fintype V] [LinearOrder V] :
    (allPairs V).card ≤ Fintype.card V * Fintype.card V := by
  calc
    _ ≤ (univ : Finset (V × V)).card := card_image_le
    _ = _ := by rw [card_univ,Fintype.card_prod]

/-- Filtering the common input order gives the exact array, not just
a permutation. This works for either side of the partition. -/
theorem ordered_filter (E : Finset (Sym2 V)) (p : Sym2 V → Bool)
    (spec : ∀ e, p e = true ↔ e ∈ E) :
    (ordered (allPairs V)).filter p = List.ofFn (edgeArray (numbering E)) := by
  letI : LinearOrder (Sym2 V) := LinearOrder.lift' edgeKey edgeKey_injective
  change _ = ordered E
  rw [ordered_asc,ordered_asc]
  apply asc_eq
  · exact (pairwise_sort (allPairs V) (· ≤ ·)).filter _
  · exact (sort_nodup (allPairs V) (· ≤ ·)).filter _
  · intro e
    rw [List.mem_filter,← ordered_asc,mem_ordered,spec]
    exact ⟨And.right,fun h => ⟨allPairs_mem e,h⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.ordered_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.mem_ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.ordered_asc
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.allPairs_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.allPairs_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.ordered_filter
