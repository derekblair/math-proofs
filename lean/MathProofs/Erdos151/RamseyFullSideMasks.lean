import MathProofs.Erdos151.RamseyFullSideFrame

/-! Encode the independent subsets of the five blanks. A private
group is recorded by four such masks, with repetitions allowed.
All table checks use kernel reduction. -/
open Finset
namespace Erdos151.MarkSums.FullSide

def masks : List ℕ := [0,1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26]

def bits (n : ℕ) : Finset (Fin 5) := univ.filter fun i => n.testBit i.val = true

def width (n : ℕ) : ℕ :=
  (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) +
    ((n >>> 3) &&& 1) + ((n >>> 4) &&& 1)

def overlap (m n : ℕ) : Bool := decide (0 < (m &&& n))

set_option maxHeartbeats 2000000 in
theorem represented : ∀ S : Finset (Fin 5), (∀ i ∈ S, ∀ j ∈ S, ¬ paired i j) →
    ∃ n ∈ masks, bits n = S := by decide +kernel

theorem properties : ∀ n ∈ masks, width n = (bits n).card ∧
    ∀ i ∈ bits n, ∀ j ∈ bits n, ¬ paired i j := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem meet_iff : ∀ m ∈ masks, ∀ n ∈ masks,
    overlap m n = true ↔ ∃ i ∈ bits m, i ∈ bits n := by decide +kernel

def bill (g : List ℕ) (f : ℕ → ℕ) : ℕ := (g.map f).sum

def paid (n m : ℕ) : ℕ := if overlap n m then 1 else 0

def hall (g : List ℕ) : Bool := masks.all fun n => decide (width n ≤ bill g (paid n))

def above (m : ℕ) := masks.filter fun n => decide (m ≤ n)

def columns : List (List ℕ) :=
  masks.flatMap fun a => (above a).flatMap fun b =>
    (above b).flatMap fun c => (above c).map fun d => [a,b,c,d]

theorem column {a b c d : ℕ} (i : a ∈ masks) (j : b ∈ masks) (k : c ∈ masks)
    (l : d ∈ masks) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    [a,b,c,d] ∈ columns :=
  List.mem_flatMap.mpr ⟨a,i,List.mem_flatMap.mpr
    ⟨b,List.mem_filter.mpr ⟨j,decide_eq_true ab⟩,List.mem_flatMap.mpr
      ⟨c,List.mem_filter.mpr ⟨k,decide_eq_true bc⟩,List.mem_map.mpr
        ⟨d,List.mem_filter.mpr ⟨l,decide_eq_true cd⟩,rfl⟩⟩⟩⟩

def profiles (k : ℕ) : List (List ℕ) :=
  columns.filter fun g => decide (bill g width = k) && hall g

end Erdos151.MarkSums.FullSide
