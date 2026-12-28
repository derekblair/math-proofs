import MathProofs.HasseJump.SignedKernelNames

/-! # The strict order restricted to retained names

The restricted order may acquire covers. Use the original cover matrix
to assign such pairs weight minus one. Original covers keep their sign
and magnitude words, including all high zero bits.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Targets (Source)

variable (x : Source)

def old (i : ℕ) := (retained x).getD i 0

def original (i : Fin (retained x).length) : Fin x.1.code.N :=
  ⟨old x i.val,in_range x (old x i.val) (by
    rw [old,getD_of_lt _ i.isLt]
    exact List.getElem_mem i.isLt)⟩

def suborder : Poset where
  code := ⟨(retained x).length,fun i j => x.1.code.lt (original x i) (original x j)⟩
  isPoset := by
    show IsStrictOrder _ (fun i j => x.1.code.rel (original x i) (original x j))
    have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
    exact { irrefl := fun i => irrefl_of x.1.code.rel (original x i)
            trans := fun _ _ _ h g => trans_of x.1.code.rel h g }

def grid {A : Type} (f : ℕ → ℕ → A) :=
  (List.range (retained x).length).map fun i =>
    (List.range (retained x).length).map fun j => f (old x i) (old x j)

def sign (i j : ℕ) :=
  bif entry (coverRows x.1.code) i j then entry x.2.1 i j else true

def magnitude (i j : ℕ) :=
  bif entry (coverRows x.1.code) i j then Binary.weight x.2.2 (i,j) else [true]

def reduce : Source := (suborder x,grid x (sign x),grid x (magnitude x))

def name (i : Fin (reduce x).1.code.N) : Fin x.1.code.N := original x i

theorem name_val (i : Fin (reduce x).1.code.N) : (name x i).val = old x i.val := rfl

theorem inj : Function.Injective (name x) := by
  intro i j e
  have hi : i.val < (retained x).length := i.isLt
  have hj : j.val < (retained x).length := j.isLt
  have same : old x i.val = old x j.val := congrArg Fin.val e
  have nd : (retained x).Nodup := List.nodup_dedup _
  simp only [old,getD_of_lt 0 hi,getD_of_lt 0 hj] at same
  exact Fin.ext (nd.getElem_inj_iff.mp same)

theorem rel (i j : Fin (reduce x).1.code.N) :
    (reduce x).1.code.rel i j ↔ x.1.code.rel (name x i) (name x j) := Iff.rfl

theorem locate (k : ℕ) (h : k ∈ retained x) : ∃ i, (name x i).val = k := by
  have lt := idxOf_lt_length h
  refine ⟨⟨(retained x).idxOf k,lt⟩,?_⟩
  change (retained x).getD ((retained x).idxOf k) 0 = k
  rw [getD_of_lt _ lt,List.getElem_idxOf lt]

theorem included (a : Fin x.1.code.N) (h : active x a) : ∃ i, name x i = a := by
  obtain ⟨i,e⟩ := locate x a.val (endpoint_mem x a h)
  exact ⟨i,Fin.ext e⟩

theorem witness (a b z : Fin x.1.code.N) (ha : active x a) (hb : active x b)
    (hz : ¬active x z) (l : x.1.code.rel a z) (r : x.1.code.rel z b) :
    ∃ i, ¬active x (name x i) ∧ x.1.code.rel a (name x i) ∧ x.1.code.rel (name x i) b := by
  obtain ⟨k,hk,h⟩ := chosen x a b z ha hb hz l r
  obtain ⟨i,e⟩ := locate x k hk
  exact ⟨i,(choices_iff x a b (name x i)).mp (e.symm ▸ h)⟩

theorem size : (reduce x).1.code.N ≤ amount x + amount x * amount x := retained_le x

theorem size_le_input : (reduce x).1.code.N ≤ x.1.code.N := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (name x) (inj x)

theorem grid_cell {A : Type} (f : ℕ → ℕ → A) (d : A) (i j : Fin (reduce x).1.code.N) :
    ((grid x f).getD i.val []).getD j.val d = f (name x i).val (name x j).val := by
  have hi : i.val < (List.range (retained x).length).length := by
    rw [List.length_range]
    exact i.isLt
  have hj : j.val < (List.range (retained x).length).length := by
    rw [List.length_range]
    exact j.isLt
  rw [grid,getD_map _ _ hi,List.getElem_range,getD_map _ _ hj,List.getElem_range] <;> rfl

theorem read_weight (i j : Fin (reduce x).1.code.N) :
    wt (reduce x) (i,j) = (bif coversB x.1.code.rel (name x i) (name x j)
      then wt x (name x i,name x j) else -1) := by
  have s : entry (reduce x).2.1 i.val j.val = sign x (name x i).val (name x j).val :=
    grid_cell x (sign x) false i j
  have m : Binary.weight (reduce x).2.2 (i.val,j.val) = magnitude x (name x i).val (name x j).val :=
    grid_cell x (magnitude x) [] i j
  simp only [wt,Targets.signed,Binary.indices,s,m,sign,magnitude,
    entry_coverRows x.1.code (name x i) (name x j)]
  cases coversB x.1.code.rel (name x i) (name x j) <;> simp [Binary.value]

theorem weights (i j : Fin (reduce x).1.code.N)
    (h : Covers x.1.code.rel (name x i) (name x j)) :
    wt (reduce x) (i,j) = wt x (name x i,name x j) := by
  rw [read_weight,(coversB_eq_true _).mpr h,Bool.cond_true]

theorem negative (i j : Fin (reduce x).1.code.N)
    (h : ¬Covers x.1.code.rel (name x i) (name x j)) :
    wt (reduce x) (i,j) < 0 := by
  rw [read_weight,Bool.eq_false_iff.mpr (mt (coversB_eq_true _).mp h),Bool.cond_false]
  decide

end HasseJump.Clique.Active
