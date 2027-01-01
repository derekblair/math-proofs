import MathProofs.HasseJump.BagDistrictFPT

/-! # Omitting vertices whose neighbors have large intersections

Use ordered pairs including the diagonal. A vertex is omitted from
the ordinary alphabet at cutoff L when every pair of its neighbors
has more than L common neighbors. All numbers remain global.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset

variable (P : Poset)

def edge (i j : ℕ) :=
  let g := coverRows P.code
  entry g i j || entry g j i

def neighbors (i : ℕ) := (List.range P.code.N).filter (edge P i)

def common (y z : Fin P.code.N) := univ.filter fun x : Fin P.code.N =>
  (edge P y.val x.val && edge P z.val x.val) = true

theorem edge_iff (x y : Fin P.code.N) :
    edge P x.val y.val = true ↔ HasseAdj P.code.rel x y := by
  simp only [edge,Bool.or_eq_true,entry_coverRows,coversB_eq_true,HasseAdj]

theorem mem_common (x y z : Fin P.code.N) :
    x ∈ common P y z ↔ HasseAdj P.code.rel y x ∧ HasseAdj P.code.rel z x := by
  simp only [common,mem_filter,mem_univ,true_and,Bool.and_eq_true,edge_iff]

def count (i j : ℕ) := ((neighbors P i).filter (edge P j)).length

theorem count_eq (y z : Fin P.code.N) :
    count P y.val z.val = (common P y z).card := by
  have eq : (neighbors P y.val).filter (edge P z.val) =
      (row (common P y z)).map Fin.val := by
    rw [neighbors,List.filter_filter,← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,common,mem_filter,mem_univ,true_and,
      Bool.and_eq_true,decide_eq_true_eq] <;> tauto
  rw [count,eq,List.length_map,row_length]

variable (L : ℕ)

def omitBit (i : ℕ) :=
  let xs := neighbors P i
  xs.all fun y => xs.all fun z => decide (L < count P y z)

def Leaf (x : Fin P.code.N) : Prop := omitBit P L x.val = true

theorem leaf_iff (x : Fin P.code.N) :
    Leaf P L x ↔ ∀ y z, HasseAdj P.code.rel x y → HasseAdj P.code.rel x z →
      L < (common P y z).card := by
  simp only [Leaf,omitBit,List.all_eq_true,neighbors,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro all y z a b
    rw [← count_eq]
    exact all y.val ⟨y.isLt,(edge_iff _ _ _).mpr a⟩ z.val ⟨z.isLt,(edge_iff _ _ _).mpr b⟩
  · rintro all i ⟨hi,ei⟩ j ⟨hj,ej⟩
    let y : Fin P.code.N := ⟨i,hi⟩
    let z : Fin P.code.N := ⟨j,hj⟩
    change L < count P y.val z.val
    rw [count_eq]
    exact all y z ((edge_iff P x y).mp ei) ((edge_iff P x z).mp ej)

def members (g : ℕ) := (Blocks.members P g).filter fun i => !(omitBit P L i)

def largest := maxList ((List.range P.code.N).map fun g => (members P L g).length)

def core (g : ℕ) := (Blocks.group P g).filter fun x => omitBit P L x.val = false

theorem mem_core (g : ℕ) (x : Fin P.code.N) :
    x ∈ core P L g ↔ x ∈ Blocks.group P g ∧ ¬ Leaf P L x := by
  rw [core,mem_filter,Leaf,Bool.eq_false_iff]

theorem members_eq (g : ℕ) : members P L g = (row (core P L g)).map Fin.val := by
  rw [members,Blocks.members_eq,List.filter_map]
  simp only [row,listing,List.filter_filter]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,mem_core,Leaf,Bool.not_eq_true',Bool.eq_false_iff,
    Bool.and_eq_true,decide_eq_true_eq] <;> tauto

theorem members_length (g : ℕ) : (members P L g).length = (core P L g).card := by
  rw [members_eq,List.length_map,row_length]

theorem le_largest (g : ℕ) : (members P L g).length ≤ largest P L := by
  by_cases h : g < P.code.N
  · exact le_maxList_of_mem (List.mem_map.mpr ⟨g,List.mem_range.mpr h,rfl⟩)
  have zero : core P L g = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h (((Blocks.mem_group P g x).mp ((mem_core P L g x).mp hx).1) ▸ Blocks.label_lt P x)
  rw [members_length,zero,card_empty]
  exact Nat.zero_le _

theorem largest_le (b : ℕ) (h : ∀ i, (core P L i).card ≤ b) : largest P L ≤ b := by
  apply maxList_le
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [members_length]
  exact h i

end HasseJump.Frontier.Exact.Pairs
