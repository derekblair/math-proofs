import MathProofs.HasseJump.SlotCompilerCost

/-! # Summing the step times at a common palette bound -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param
open Extrema.Program (Packet)
noncomputable section

def history (q : Task) :=
  foldAccs (step rules q.1 q.2.1) ([],[],[]) q.2.2

def work (τ : Tick → ℕ) (q : Task) :=
  ((history q).map fun a => τ ((q.1,q.2.1),a.1,a.2)).sum + q.2.2.length + 1

private theorem size_at_step (q : Task) (a : State × Node) (ha : a ∈ history q) :
    tickCost ((q.1,q.2.1),a.1,a.2) ≤ charge allowance q + workspace q + 2 := by
  unfold history at ha
  obtain ⟨i,_,eq,m⟩ := mem_foldAccs ha
  have state : csize a.1 ≤ workspace q := by
    rw [eq]
    exact scan_size _ _ _ (by rw [List.length_take]; exact min_le_right _ _)
  have h := csize_le_of_mem m
  change csize (q.1,q.2.1) + (csize a.1 + csize a.2 + 1) + 1 + allowance q.1 ≤
    csize q.1 + (csize q.2.1 + csize q.2.2 + 1) + 1 + allowance q.1 + workspace q + 2
  rw [csize_prod]
  omega

theorem work_bound {τ : Tick → ℕ} (h : PolyIn τ tickCost) :
    PolyIn (work τ) (charge allowance) := by
  obtain ⟨c,e,hτ⟩ := h
  have power : PolyIn (fun z : ℕ => c*(z+1)^e) id := ⟨c,e,fun _ => le_rfl⟩
  have each := PolyIn.comp (f := fun q : Task => charge allowance q + workspace q + 2)
    power ((PolyIn.self.add poly_workspace).add (PolyIn.const 2))
  have len : PolyIn (fun q : Task => q.2.2.length) (charge allowance) :=
    PolyIn.self.mono fun q => (length_le_csize_env q.2).trans
      ((csize_snd_le q).trans (Nat.le_add_right _ _))
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun q => ?_
  unfold work
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have eq : (history q).length = q.2.2.length := foldAccs_length _ _ _
  rw [← eq]
  apply sum_map_le_of_mem
  intro a ha
  exact (hτ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ (size_at_step q a ha)) _))

variable {M : CostModel}

theorem scan_time (p : Within M (charge allowance) rules) :
    Within M (charge allowance) (fun q : Task => scan q.1 q.2.1 q.2.2) := by
  have start : PTS M fun q : Task => ((q.1,q.2.1),(([],[],[]) : State),q.2.2) :=
    (PTS.fst.pair PTS.snd.fst').pair ((PTS.const ([],[],[])).pair PTS.snd.snd')
  obtain ⟨τ,exec,bound⟩ := (step_time p).1
  obtain ⟨t,init,lim⟩ := start.1
  have small : PolyIn (fun q : Task => csize q) (charge allowance) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  refine ⟨⟨fun q => t q + work τ q,M.comp init (M.foldl exec),
    (PolyIn.comp (f := id) lim small).add (work_bound bound)⟩,?_⟩
  exact poly_workspace.mono fun q => scan_size _ _ _ le_rfl

theorem process_time (p : Within M (charge allowance) rules) :
    Within M (charge allowance) process := by
  have finish : PTS M fun q : ℕ × State =>
      bif decide (q.1 = 0) then ((0,[],[(0,0)]) : Packet) else (q.1,q.2.1,q.2.2.2) :=
    PTS.cond' (PTS.eq' PTS.fst (PTS.const 0)) (PTS.const (0,[],[(0,0)]))
      (PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.snd'))
  have n : Within M (charge allowance) (fun q : Task => q.2.1) :=
    Within.of_pts PTS.snd.fst' (fun _ => Nat.le_add_right _ _)
  exact (n.pair (scan_time p)).post finish

theorem compiler_time (p : Within M (charge allowance) rules) :
    Within M (charge allowance) emitter :=
  Within.pre (r := fun q : Task => allowance q.1) pts_input (process_time p)
    (fun q => allowance q.1) (fun _ => rfl)

theorem index_time (p : Within M (charge allowance) rules) :
    Within M (fun q : Input => csize q + allowance (q.1.1+2)) (counts (reduced emitter)) ∧
    Within M (querySize allowance) (walk (reduced emitter)) ∧
    Within M (fun q : PosetCode × Source × Binary.Word => csize q + allowance (q.2.1.1+2))
      (optimal (reduced emitter)) :=
  index_bounds (compiler_time p)

end
end HasseJump.Clique.Slots.Syntax.Compiler
