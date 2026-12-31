import MathProofs.HasseJump.BagGrowthTime

/-! # Charging all calls, including repetitions after a failed insertion -/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param

variable {M : CostModel} {b : ℕ → ℕ} {t : Input → ℕ} {d : Input → Bool}

theorem scan_time (ok : Answers d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.val.1 + csize q)) :
    ∃ u, M.Runs (scan ok) u ∧
      PolyIn u (fun q => b (max 2 q.1) + csize q) := by
  obtain ⟨u,step,C,e,bound⟩ := tick_time ok run cost
  have js := pts_steps (M := M)
  obtain ⟨_,setup,init⟩ := ((PTS.const (0 : ℕ)).pair (pts_start.pair js)).1
  let scale := fun q : Question => b (max 2 q.1) + csize q
  let cap := fun q => scale q + 3 * csize q + 10
  let unit := fun q => C * (cap q + 1)^e
  have self : PolyIn scale scale := PolyIn.self
  have source : PolyIn (fun q : Question => csize q) scale :=
    self.mono fun _ => Nat.le_add_left _ _
  have count : PolyIn (fun q => (steps q).length) scale :=
    (PolyIn.comp (f := id) js.2 source).mono fun _ => length_le_csize _
  have pc : PolyIn cap scale := (self.add ((PolyIn.const 3).mul source)).add (PolyIn.const 10)
  have power : PolyIn (fun z : ℕ => C * (z+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  have charge : PolyIn unit scale := PolyIn.comp (f := cap) power pc
  have before := PolyIn.comp (f := id) init source
  have runAll := M.comp setup (M.foldl step)
  refine ⟨_,M.mono runAll ?_,
    before.add (((count.mul charge).add count).add (PolyIn.const 1))⟩
  intro q
  let history := foldAccs (fun s _ => tick ok s) (start q) (steps q)
  have each : ∀ p ∈ history, u (0,p.1,p.2) ≤ unit q := by
    intro p m
    refine (bound (0,p.1,p.2)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _))
    change b p.1.val.2.2 + csize ((0 : ℕ),p.1,p.2) ≤
      b (max 2 q.1) + csize q + 3 * csize q + 10
    obtain ⟨le,size⟩ := visited ok q m
    have := mono le
    omega
  have sum := sum_map_le_of_mem (v := fun p : Cursor × ℕ => u (0,p.1,p.2)) each
  rw [show history.length = (steps q).length from foldAccs_length _ _ _] at sum
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right sum _) _) _

theorem check_time (ok : Answers d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.val.1 + csize q)) :
    ∃ u, M.Runs (check ok) u ∧ PolyIn u (fun q => b (max 2 q.1) + csize q) := by
  obtain ⟨_,search,hs⟩ := scan_time ok mono run cost
  obtain ⟨_,post,hp⟩ := (pts_finish (M := M)).1
  let scale := fun q : Question => b (max 2 q.1) + csize q
  have source : PolyIn (fun q : Question => csize q) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have size : PolyIn (fun q => csize (scan ok q)) scale := by
    refine (((PolyIn.const 3).mul source).add (PolyIn.const 6)).mono fun q => ?_
    obtain ⟨same,le,cap,_⟩ := scan_spec ok q
    exact cursor_size q _ same le cap
  refine ⟨_, ?_, hs.add (PolyIn.comp (f := scan ok) hp size)⟩
  show M.Runs (fun q => finish (scan ok q)) _
  exact M.comp search post

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
