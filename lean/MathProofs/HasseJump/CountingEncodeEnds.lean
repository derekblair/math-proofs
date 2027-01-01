import MathProofs.HasseJump.CountingEncodeBound
import MathProofs.HasseJump.CountingBinaryRun

/-! # Binary outputs for the promised counter and for the source class

Both width programs use data present in the input or in the computed
formula. Neither needs to know a majorant in a time bound.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param CountingEncode

variable {M : CostModel}

private theorem vertices :
    ∃ c, M.Runs fours.size (fun _ => c) := by
  obtain ⟨a,read⟩ := M.ident (α := Four)
  have raw := M.recode read
    (g := fun y : Four => (y.val.val.1.code.toData,y.val.val.2)) fun _ => rfl
  obtain ⟨b,first⟩ := M.fst (α := ℕ × List (List Bool)) (β := List ℕ × ℕ)
  obtain ⟨c,n⟩ := M.fst (α := ℕ) (β := List (List Bool))
  have extract := M.comp (M.comp raw first) n
  exact ⟨a+b+c,extract⟩

theorem counter_width : HasWidth M fours countFour := by
  have cap : PTS M fun n : ℕ => n*n + 1 :=
    (PTS.ident.mul PTS.ident).add (PTS.const 1)
  obtain ⟨a,read⟩ := vertices (M := M)
  obtain ⟨t,make,pt⟩ := cap.1
  have n : PolyIn fours.size fours.size := PolyIn.self
  have sz : PolyIn (fun y => csize (fours.size y)) fours.size := n.add (PolyIn.const 1)
  obtain ⟨c,e,h⟩ := (PolyIn.const a).add (PolyIn.comp (f := fours.size) pt sz)
  obtain ⟨d,r,h'⟩ := (n.mul n).add (PolyIn.const 1)
  have compute := M.comp read make
  exact ⟨fun y => fours.size y * fours.size y + 1,
    ⟨_,compute,fun _ => c,e,h⟩,⟨fun _ => d,r,h'⟩,answer_bits⟩

theorem counter_iff :
    FPTComputable M fours binaryAnswer ↔ FPTComputable M fours countFour :=
  word_iff counter_width

end HasseJump.AnchorOrder.Batch

namespace HasseJump.WeightedCNF
open HasseTreedepth Param CountingEncode

variable {M : CostModel} {P : Problem}

theorem model_bits (k n : ℕ) (rs : Rows) : (Nat.card (Models k n rs)).size ≤ n+1 := by
  classical
  have h := Fintype.card_le_of_injective (fun s : Models k n rs => s.val)
    Subtype.val_injective
  rw [Fintype.card_finset,Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_succ (by decide)))

private theorem formula_width (w : ℕ) :
    HasWidth M (weighted w).base (weighted w).value := by
  have data : PTS M fun x : Input w => x.val := PTS.ident.recode fun _ => rfl
  have cap : PTS M fun x : Input w => x.val.2.1 + 1 := data.snd'.fst'.add (PTS.const 1)
  obtain ⟨c,e,h⟩ := cap.2
  refine ⟨fun x : Input w => x.val.2.1 + 1,
    FPTComputable.of_pt (P := (weighted w).base) cap.1 PolyIn.self,⟨fun _ => c,e,?_⟩,
    fun x => model_bits x.val.1 x.val.2.1 x.val.2.2⟩
  intro x
  exact (Nat.le_succ _).trans (h x)

/-- Compute the width by actually running the parsimonious reduction
and reading the declared variable count from its result. -/
theorem source_width (h : SharpW1 M P) : HasWidth M P.base P.value := by
  obtain ⟨w,_,⟨r⟩⟩ := h
  obtain ⟨cap,⟨_,width,ht⟩,small,le⟩ := formula_width (M := M) w
  obtain ⟨_,make,hm⟩ := r.reduction.computable
  refine ⟨fun x => cap (r.reduction.map x),
    ⟨_,M.comp make width,sum_time hm (pull_time r ht)⟩,pull_time r small,fun x => ?_⟩
  rw [r.exactCount]
  exact le _

theorem source_iff (h : SharpW1 M P) :
    FPTComputable M P.base (fun x => word (P.value x)) ↔ FPTComputable M P.base P.value :=
  word_iff (source_width h)

end HasseJump.WeightedCNF
