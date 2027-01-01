import MathProofs.HasseJump.AnchorBatch

/-! # Restricting the counter to diameter four

The extra promise uses the same supplied deletion list and adds no
symbols to the query. Each tagged reply keeps its prime.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param Clique.Slots.Syntax

abbrev Four := {y : Modulator.Target //
  FourAfter (HasseAdj y.val.1.code.rel) (deletionSet y.val.1.code.N y.val.2.1)}

instance : Code Four := Code.via Subtype.val Subtype.val_injective

def fours : Parameterized where
  I := Four
  size y := y.val.val.1.code.N
  param y := y.val.val.2.1.length

noncomputable def countFour (y : Four) := Modulator.countTarget y.val

namespace Batch

abbrev Tagged := ℕ × Four

noncomputable def tagged (x : Batch) (p : ℕ) : Tagged := by
  refine (p,⟨(line x p).2,?_⟩)
  obtain ⟨_,_,_,_,_,four,_⟩ := query_spec (expand (x.2.2.1,p,x.2.2.2))
  exact four

noncomputable def requests (x : Batch) : List Tagged :=
  (List.range x.1).map fun i => tagged x ((scan x.2.1 (2^x.1*x.2.1)).getD i 0)

theorem requests_time {M : CostModel} : Within M budget requests := by
  have same (x : Batch) : enc (requests x) = enc (calls x) := by
    simp only [enc_list,requests,calls,emit,List.map_map]
    rfl
  obtain ⟨⟨t,run,h⟩,s⟩ := calls_time (M := M)
  exact ⟨⟨t,M.recode run same,h⟩,s.mono fun x => (congrArg BTree.size (same x)).le⟩

theorem request_param {x : Batch} {q : Tagged} (m : q ∈ requests x) :
    fours.param q.2 = 2 * x.2.2.1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact build_param (x.2.2.1,(scan x.2.1 (2^x.1*x.2.1)).getD i 0,x.2.2.2)

theorem request_size {x : Batch} {q : Tagged} (m : q ∈ requests x) :
    fours.size q.2 ≤ csize (requests x) :=
  q.2.val.val.1.code.N_le_csize.trans ((csize_fst_le q.2.val.val).trans
    ((csize_snd_le q).trans (csize_le_of_mem m)))

noncomputable def reply (q : Tagged) := (q.1,countFour q.2)
noncomputable def answers (x : Batch) := (requests x).map reply

theorem answers_eq (x : Batch) :
    answers x = (calls x).map (fun q => (q.1,Modulator.countTarget q.2)) := by
  simp only [answers,requests,calls,emit,List.map_map]
  rfl

end Batch
end HasseJump.AnchorOrder
