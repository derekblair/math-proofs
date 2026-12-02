import Mathlib

namespace ChainPairCatalogue

def cuts := List.range 5

def singletonCodes : List (ℕ × ℕ) :=
  cuts.flatMap fun a => (cuts.filter (fun b => decide (a≤b ∧ (a,b)≠(0,4)))).map (a,·)

def pairCodes : List (ℕ × ℕ × ℕ × ℕ) :=
  cuts.flatMap fun a => cuts.flatMap fun b => cuts.flatMap fun c =>
    (cuts.filter fun d => decide (a≤b ∧ b≤c ∧ c≤d)).map (a,b,c,·)

theorem singleton_size : singletonCodes.length=14 := by decide +kernel
theorem pair_size : pairCodes.length=70 := by decide +kernel

theorem singleton_complete (a b : ℕ) (hb : b<5) (hab : a≤b)
    (h : (a,b)≠(0,4)) : (a,b)∈singletonCodes := by
  unfold singletonCodes cuts
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr hb,
      by simp [hab,h]⟩,rfl⟩⟩

theorem pair_complete (a b c d : ℕ) (hd : d<5)
    (hab : a≤b) (hbc : b≤c) (hcd : c≤d) : (a,b,c,d)∈pairCodes := by
  unfold pairCodes cuts
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr hd,
    by simp [hab,hbc,hcd]⟩,rfl⟩

#print axioms singleton_size
#print axioms pair_size
#print axioms singleton_complete
#print axioms pair_complete
end ChainPairCatalogue
