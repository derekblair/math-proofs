import MathProofs.HasseJump.SignedKernelNames
import MathProofs.HasseJump.StrictPath

/-! # Reachability when every usable cover can be traversed backwards

Include loops so the path test also recognizes an isolated vertex.
Only original covers of nonnegative weight give reverse steps.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram Relation
open Targets (Source)

variable (x : Source)

def step (i j : ℕ) :=
  decide (i = j) || (entry (rowsOf x.1.code.lt) i j || usable x j i)

def reaches (i j : ℕ) := StrictPath.cell (step x) x.1.code.N i j

def Reach (a b : Fin x.1.code.N) :=
  TransGen (fun i j => i = j ∨ x.1.code.rel i j ∨
    (Covers x.1.code.rel j i ∧ 0 ≤ wt x (j,i))) a b

def past (i : ℕ) := (List.range x.1.code.N).filter fun j => reaches x j i

def block (i : ℕ) := (List.range x.1.code.N).filter fun j => reaches x j i && reaches x i j

def representative (i : ℕ) := maxList (block x i)

variable (a b : Fin x.1.code.N)

theorem reaches_iff : reaches x a.val b.val = true ↔ Reach x a b := by
  have same : (fun i j : Fin x.1.code.N => step x i.val j.val = true) =
      (fun i j => i = j ∨ x.1.code.rel i j ∨
        (Covers x.1.code.rel j i ∧ 0 ≤ wt x (j,i))) := by
    funext i j
    apply propext
    rw [step,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,Bool.or_eq_true,
      entry_rowsOf x.1.code i.isLt j.isLt,usable_iff] <;> exact Iff.rfl
  change (StrictPath.matrix (step x) x.1.code.N).rel a b ↔ _
  rw [StrictPath.matrix_rel,same] <;> exact Iff.rfl

theorem reflexive : Reach x a a := TransGen.single (.inl rfl)

theorem forward (h : x.1.code.rel a b) : Reach x a b := TransGen.single (.inr (.inl h))

theorem backward (h : Covers x.1.code.rel a b) (g : 0 ≤ wt x (a,b)) :
    Reach x b a := TransGen.single (.inr (.inr ⟨h,g⟩))

theorem past_iff : b.val ∈ past x a.val ↔ Reach x b a := by
  rw [past,List.mem_filter,List.mem_range,and_iff_right b.isLt,reaches_iff]

theorem block_iff : b.val ∈ block x a.val ↔ Reach x b a ∧ Reach x a b := by
  rw [block,List.mem_filter,List.mem_range,and_iff_right b.isLt,Bool.and_eq_true,
    reaches_iff,reaches_iff]

theorem representative_mem : representative x a.val ∈ block x a.val := by
  have m := (block_iff x a a).mpr ⟨reflexive x a,reflexive x a⟩
  apply maxList_mem
  intro e
  rw [e] at m
  exact List.not_mem_nil m

theorem representative_lt : representative x a.val < x.1.code.N :=
  List.mem_range.mp (List.mem_filter.mp (representative_mem x a)).1

theorem representative_le (h : Reach x a b) (g : Reach x b a) :
    representative x a.val ≤ representative x b.val := by
  let r : Fin x.1.code.N := ⟨_,representative_lt x a⟩
  obtain ⟨ra,ar⟩ := (block_iff x a r).mp (representative_mem x a)
  exact le_maxList_of_mem ((block_iff x b r).mpr
    ⟨TransGen.trans ra h,TransGen.trans g ar⟩)

theorem representative_iff :
    representative x a.val = representative x b.val ↔ Reach x a b ∧ Reach x b a := by
  constructor
  · intro eq
    let r : Fin x.1.code.N := ⟨_,representative_lt x a⟩
    obtain ⟨ra,ar⟩ := (block_iff x a r).mp (representative_mem x a)
    have m : representative x a.val ∈ block x b.val := eq.symm ▸ representative_mem x b
    obtain ⟨rb,br⟩ := (block_iff x b r).mp m
    exact ⟨TransGen.trans ar rb,TransGen.trans br ra⟩
  · rintro ⟨h,g⟩
    exact le_antisymm (representative_le x a b h g) (representative_le x b a g h)

end HasseJump.Clique.Active.Scc
