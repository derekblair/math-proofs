import MathProofs.DyadicRank.StoredSynthPoints

/-! Enumerate instructions on already numbered registers. Allow
arbitrary aliasing and overwrites, as in the reverse interpreter. -/
namespace DyadicRank.StoredSynth
open Tape Tape.Formula Tape.Ram
open StoredJet (Site)
variable {I : Type} {n p k : ℕ}

def registers (n p k : ℕ) : List (File (Site n p) k) :=
  (sites n p).map Sum.inl ++ (List.finRange (k+1)).map Sum.inr

theorem registers_mem (i : File (Site n p) k) : i ∈ registers n p k := by
  cases i <;> simp [registers,mem_sites]

def gates (r : List I) : List (Gate I) :=
  let pairs := r ×ˢ r
  ([.const 0,.const 1,.const (-1)] : List (Gate I)) ++
    pairs.map (fun t => .add t.1 t.2) ++ pairs.map (fun t => .mul t.1 t.2)

theorem gates_mem (r : List I) (hr : ∀ i, i ∈ r) (g : Gate I) :
    g ∈ gates r ↔ Simple g := by
  cases g with
  | const z => simp [gates,Simple]
  | add a b =>
    refine iff_of_true ?_ True.intro
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨hr a,hr b⟩,rfl⟩))))
  | mul a b =>
    refine iff_of_true ?_ True.intro
    exact List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨hr a,hr b⟩,rfl⟩))

def alphabet (n p k : ℕ) :=
  let r := registers n p k
  r ×ˢ gates r

theorem alphabet_mem (t : File (Site n p) k × Gate (File (Site n p) k)) :
    t ∈ alphabet n p k ↔ Simple t.2 := by
  obtain ⟨i,g⟩ := t
  simp only [alphabet,List.mem_product,registers_mem,true_and,gates_mem _ registers_mem]

def radix (s k : ℕ) :=
  let u := s+(k+1)
  u * (3+u*u+u*u)

theorem alphabet_length (n p k : ℕ) :
    (alphabet n p k).length = radix ((2+p)*n) k := by
  have hr : (registers n p k).length = (2+p)*n+(k+1) := by
    simp only [registers,List.length_append,List.length_map,sites_length,List.length_finRange]
  simp only [alphabet,gates,List.length_product,List.length_append,List.length_map,hr,
    List.length_cons,List.length_nil,radix]

end DyadicRank.StoredSynth
