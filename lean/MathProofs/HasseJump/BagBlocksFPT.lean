import MathProofs.HasseJump.BagBlocksTime
import MathProofs.HasseJump.BagActiveFPT

/-! # Output criterion for the component table

Unused numbers give one empty assignment each. Duplicated keys and
the suffix list are all counted in the output.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param
open Transfer.Traversal (universeIndex)
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)
open Active (OnFamily)

def finalTable (P : Poset) := table P (least P) (P.code.N+1)

theorem final_length (P : Poset) :
    (finalTable P).length =
      ((List.range P.code.N).map fun i => 3^(group P i).card).sum + (P.code.N+1) := by
  rw [finalTable,table_length,keys,List.length_append,List.length_map,List.length_range,
    List.length_flatMap]
  simp only [assignments_length,members_length,Function.comp_def]

private theorem sum_ge {l : List ℕ} {a : ℕ} (m : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => exact (List.not_mem_nil m).elim
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

theorem final_bounds (P : Poset) :
    3^largest P ≤ (finalTable P).length ∧
      (finalTable P).length ≤ P.code.N * 3^largest P + (P.code.N+1) := by
  rw [final_length]
  constructor
  · by_cases h : P.code.N = 0
    · have e : largest P = 0 := by simp [largest,h,maxList]
      rw [e,pow_zero]
      omega
    have ne : ((List.range P.code.N).map fun i => (members P i).length) ≠ [] := by
      intro e
      have len := congrArg List.length e
      simp only [List.length_map,List.length_range,List.length_nil] at len
      exact h len
    obtain ⟨i,m,eq⟩ := List.mem_map.mp (maxList_mem ne)
    have hit : 3^largest P ∈ (List.range P.code.N).map (fun i => 3^(group P i).card) := by
      refine List.mem_map.mpr ⟨i,m,?_⟩
      change 3^(group P i).card = 3^largest P
      rw [← members_length]
      exact congrArg (fun a : ℕ => (3 : ℕ)^a) eq
    exact (sum_ge hit).trans (Nat.le_add_right _ _)
  · have cap : ∀ i ∈ List.range P.code.N, 3^(group P i).card ≤ 3^largest P := by
      intro i _
      rw [← members_length]
      exact Nat.pow_le_pow_right (by decide) (le_largest P i)
    have le := sum_map_le_of_mem (v := fun i => 3^(group P i).card) cap
    rw [List.length_range] at le
    exact Nat.add_le_add_right le _

theorem final_time (M : CostModel) :
    ∃ τ, M.Runs finalTable τ ∧ PolyIn τ (fun P => 3^largest P + csize P) := by
  have v : PTS M fun q : BlockPad => q.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun q : BlockPad => 3^largest q.val.1) csize :=
    v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  have cost : PTS M fun q : BlockPad => finalTable q.val.1 :=
    pts_table v.fst' (pts_least v.fst' power) power
  exact unpadPower (f := finalTable) (PTS.const 3) pts_largest cost

def smallTable (A : Poset → Prop) := OnFamily A fun P => 3^largest P

private theorem verticesBound (A : Poset → Prop) : OnFamily A (fun P => P.code.N) :=
  ⟨fun _ => 1,1,fun _ _ => by simp⟩

variable {A : Poset → Prop}

theorem small_of_writer {f : Poset → Bank} (h : Power.FPTOn treeModel A f)
    (wide : ∀ P, A P → 3^largest P ≤ (f P).length) : smallTable A := by
  obtain ⟨τ,run,time⟩ := h
  obtain ⟨a,c,depth⟩ := machine run
  have bound : OnFamily A τ := time
  have affine : PolyIn (fun P => a + c*(τ P+1)) τ :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  obtain ⟨g,e,le⟩ := ((verticesBound A).poly polyIn_csize_posets).add (bound.poly affine)
  refine ⟨g,e,fun P hp => ?_⟩
  have power := ((wide P hp).trans (list_depth (f P))).trans (depth P)
  rw [Nat.add_assoc] at power
  exact power.trans (le P hp)

theorem writer_of_small (M : CostModel) (h : smallTable A) :
    Power.FPTOn M A finalTable := by
  obtain ⟨τ,run,time⟩ := final_time M
  unfold smallTable at h
  exact ⟨τ,run,(h.add ((verticesBound A).poly polyIn_csize_posets)).poly time⟩

theorem writer_iff (A : Poset → Prop) :
    Power.FPTOn treeModel A finalTable ↔ smallTable A :=
  ⟨fun h => small_of_writer h (fun P _ => (final_bounds P).1),writer_of_small treeModel⟩

theorem joint_of_small (M : CostModel) (h : smallTable A) :
    ∃ t, M.Runs joint t ∧ OnFamily A t := by
  obtain ⟨t,run,cost⟩ := joint_time M
  have width : OnFamily A (fun P => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) :=
    ⟨fun w => Q (universeIndex w),0,fun _ _ => by simp⟩
  unfold smallTable at h
  exact ⟨t,run,(width.add (h.add (verticesBound A))).poly cost⟩

end HasseJump.Frontier.Exact.Blocks
