import MathProofs.HasseJump.BagSlicesRange
import MathProofs.HasseJump.BagSlicesBank

/-! # A sharp time criterion for emitting all the two-boundary rows

A family can have arbitrarily large orders at the initial widths.
The obstruction concerns the full table, including repetitions.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Transfer.Traversal
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

variable {A : Poset → Prop}

theorem covered_of_writer {f : Poset → Bank} (cost : Power.Affordable treeModel A f)
    (wide : ∀ P, A P → 2 ≤ P.code.N →
      (P.code.N+1)^(treewidth (HasseAdj P.code.rel)+1) ≤ (f P).length) : Covered A := by
  obtain ⟨t,run,time⟩ := cost
  obtain ⟨a,c,depth⟩ := machine run
  have n : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have input := PolyIn.comp (f := fun x : {P : Poset // A P} => x.val) polyIn_csize_posets n
  obtain ⟨C,e,le⟩ := (input.add (PolyIn.const a)).add
    ((PolyIn.const c).mul (time.add (PolyIn.const 1)))
  refine ⟨2*e,(C*2^e + e)*2 + 1,fun P hp => lower_region (c := C) (e := e) ?_⟩
  intro hn
  exact (((wide P hp hn).trans (list_depth (f P))).trans (depth P)).trans (le ⟨P,hp⟩)

private theorem small_power {X : Type} {f s : X → ℕ} (h : ∀ x, f x ≤ s x + 1) (j : ℕ) :
    PolyIn (fun x => (f x)^j) s :=
  ⟨1,j,fun x => by rw [one_mul]; exact Nat.pow_le_pow_left (h x) j⟩

theorem writer_of_covered (M : CostModel) (h : Covered A) :
    Power.Affordable M A finalTable := by
  obtain ⟨K,d,all⟩ := h
  obtain ⟨t,run,time⟩ := final_time M
  let X := {P : Poset // A P}
  have n : PolyIn (fun x : X => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have b (j : ℕ) : PolyIn (fun x : X => Power.base x.val ^ j) Power.scale :=
    small_power (f := fun x : X => Power.base x.val)
      (fun x => (Nat.le_add_right _ x.val.code.N).trans (Nat.le_succ _)) j
  have w : PolyIn (fun x : X => Q (universeIndex (treewidth (HasseAdj x.val.code.rel))))
      Power.scale := by
    refine (b 73).mono fun x => ?_
    apply (Nat.le_succ _).trans
    dsimp only [Power.base]
    rw [← pow_mul,Nat.mul_comm _ 73]
    exact width_factor _
  have fixed : PolyIn (fun x : X => (x.val.code.N+1)^(5*(K+1)+1)) Power.scale :=
    small_power (f := fun x : X => x.val.code.N+1)
      (fun x => Nat.succ_le_succ (Nat.le_add_left _ _)) _
  have space : PolyIn (fun x : X =>
      (x.val.code.N+1)^(5*(treewidth (HasseAdj x.val.code.rel)+1)+1)) Power.scale :=
    (fixed.add (b (6*d))).mono fun x => upper_region (all x.val x.property)
  exact ⟨t,run,PolyIn.comp (f := fun x : X => x.val) time ((w.add space).add n)⟩

theorem writer_iff (A : Poset → Prop) :
    Power.Affordable treeModel A finalTable ↔ Covered A :=
  ⟨fun h => covered_of_writer h (fun P _ => final_wide P),writer_of_covered treeModel⟩

theorem exact_of_writer (M : CostModel) (h : Power.Affordable treeModel A finalTable) :
    ∃ K d, FPTComputable M jumpProblem (adaptive K d) ∧
      ∀ P, A P → (adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  obtain ⟨K,d,all⟩ := (writer_iff A).mp h
  exact ⟨K,d,fpt_adaptive M K d,fun P hp => region_exact (all P hp)⟩

end HasseJump.Frontier.Exact.Slices
