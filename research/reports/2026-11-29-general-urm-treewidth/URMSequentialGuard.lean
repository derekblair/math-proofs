import URMSequentialCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing Assembly Finset
/-- Process all bits even if the first bit is set. -/
def anySet : (k : ℕ) → Bus k → Output Bool
  | 0, _ => ⟨false,0⟩
  | k+1, x =>
    let z := anySet k (fun i => x i.succ)
    ⟨x 0 || z.value,z.gates+1⟩

theorem anySet_gates (k : ℕ) (x : Bus k) : (anySet k x).gates = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [anySet,ih]

theorem anySet_iff (k : ℕ) (x : Bus k) :
    (anySet k x).value = true ↔ ∃ i, x i = true := by
  induction k with
  | zero =>
    exact ⟨fun h => (Bool.false_ne_true h).elim,fun ⟨i,_⟩ => Fin.elim0 i⟩
  | succ k ih =>
    simp only [anySet,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨i.succ,h⟩
    · rintro ⟨i,h⟩
      cases i using Fin.cases
      · exact .inl h
      · rename_i j
        exact .inr ⟨j,h⟩

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Unordered pairs absent from the bank, including diagonal pairs.
This list depends only on the vertex universe and the introduced edges. -/
def outside (E : Finset (Sym2 V)) :=
  (univ : Finset (V × V)).image (fun p => s(p.1,p.2)) \ E

theorem outside_size (E : Finset (Sym2 V)) :
    (outside E).card ≤ Fintype.card V * Fintype.card V := by
  calc
    _ ≤ ((univ : Finset (V × V)).image (fun p => s(p.1,p.2))).card :=
      card_le_card sdiff_subset
    _ ≤ (univ : Finset (V × V)).card := card_image_le
    _ = _ := by rw [card_univ,Fintype.card_prod]

theorem outside_mem (E : Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ outside E ↔ e ∉ E := by
  rw [outside,mem_sdiff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact mem_image.mpr ⟨ofLex (edgeKey e),mem_univ _,edgeKey_pair e⟩

def extraBits (E Q : Finset (Sym2 V)) := flags (numbering (outside E)) Q

theorem extraBits_iff (E Q : Finset (Sym2 V)) :
    (anySet (outside E).card (extraBits E Q)).value = true ↔ ¬ Q ⊆ E := by
  rw [anySet_iff]
  let f := numbering (outside E)
  constructor
  · rintro ⟨i,hi⟩ sub
    change decide ((f i).val ∈ Q) = true at hi
    have mem : (f i).val ∈ Q := of_decide_eq_true hi
    exact ((outside_mem E _).mp (f i).property) (sub mem)
  · intro bad
    by_contra none
    apply bad
    intro e he
    by_contra absent
    obtain ⟨i,eq⟩ := f.surjective ⟨e,(outside_mem E e).mpr absent⟩
    have mem : (f i).val ∈ Q := by rw [eq]; exact he
    exact none ⟨i,decide_eq_true mem⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.anySet_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.anySet_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.outside_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.outside_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.extraBits_iff
