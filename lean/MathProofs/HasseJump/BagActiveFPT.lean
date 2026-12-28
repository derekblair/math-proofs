import MathProofs.HasseJump.BagActiveWriter

/-! # Arbitrary width dependence for the reduced table

A single degree on the vertex count is essential to this formulation.
A bound on the number of nonisolates per width is sufficient but the
criterion also permits logarithmic growth with the total order size.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param
open Transfer.Traversal (universeIndex)
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

def OnFamily (A : Poset → Prop) (t : Poset → ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (e : ℕ), ∀ P, A P →
    t P ≤ g (treewidth (HasseAdj P.code.rel)) * (P.code.N+1)^e

variable {A : Poset → Prop} {t u : Poset → ℕ}

theorem OnFamily.add (h : OnFamily A t) (l : OnFamily A u) :
    OnFamily A fun P => t P + u P := by
  obtain ⟨a,d,left⟩ := h
  obtain ⟨b,e,right⟩ := l
  refine ⟨fun w => a w + b w,d+e,fun P hp => ?_⟩
  rw [add_mul]
  have pos := Nat.succ_pos P.code.N
  exact Nat.add_le_add
    ((left P hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right d e))))
    ((right P hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left e d))))

theorem OnFamily.poly (h : OnFamily A t) (p : PolyIn u t) : OnFamily A u := by
  obtain ⟨g,d,bound⟩ := h
  obtain ⟨c,e,time⟩ := p
  exact ⟨fun w => Param.sup (fun _ => c) 0 * (g w+1)^e,d*e,fun P hp =>
    (time P).trans (query_bound (fun _ => c) e (le_refl 0) (bound P hp))⟩

private theorem verticesBound (A : Poset → Prop) : OnFamily A (fun P => P.code.N) :=
  ⟨fun _ => 1,1,fun _ _ => by simp⟩

def smallTable (A : Poset → Prop) := OnFamily A fun P => 3^(vertices P).length

theorem small_of_writer {f : Poset → Bank} (h : Power.FPTOn treeModel A f)
    (wide : ∀ P, A P → 3^(vertices P).length ≤ (f P).length) : smallTable A := by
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
    Power.FPTOn M A reducedTable := by
  obtain ⟨τ,run,time⟩ := reduced_time M
  unfold smallTable at h
  exact ⟨τ,run,(h.add ((verticesBound A).poly polyIn_csize_posets)).poly time⟩

theorem writer_iff (A : Poset → Prop) :
    Power.FPTOn treeModel A reducedTable ↔ smallTable A :=
  ⟨fun h => small_of_writer h (fun P _ => (reduced_length P).ge),writer_of_small treeModel⟩

theorem joint_of_small (M : CostModel) (h : smallTable A) :
    ∃ t, M.Runs joint t ∧ OnFamily A t := by
  obtain ⟨t,run,cost⟩ := joint_time M
  have width : OnFamily A (fun P => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) :=
    ⟨fun w => Q (universeIndex w),0,fun _ _ => by simp⟩
  unfold smallTable at h
  exact ⟨t,run,(width.add (h.add (verticesBound A))).poly cost⟩

end HasseJump.Frontier.Exact.Active
