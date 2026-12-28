import MathProofs.HasseJump.ExpressionSaturateMinimum

/-! # Total machine cost with no future matrix factor -/

namespace HasseJump.Clique.Search.Saturated
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (nextGuess)
open Profiles (width original_spec)

def effort (d : Bool) (p : Poset) := volume p.code.N (width d p) + p.code.N

private abbrev Tick := Poset × ℕ × ℕ

theorem tick_time (M : CostModel) (d : Bool) :
    Within M (fun q : Tick => volume q.1.code.N q.2.1 + csize q)
      (fun q => nextGuess (wins d q.1) q.2.1) := by
  have k : PTS M fun q : Tick => q.2.1 := PTS.snd.fst'
  have p : PTS M fun q : Tick => q.1.code := PTS.fst.comp pts_posetCode
  have trial := Numeric.trial_time d p k
  have choose : PTS M fun z : ℕ × List Tape =>
      nextGuess (fun _ => decide (0 < z.2.length)) z.1 := by
    refine (PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' PTS.snd)) PTS.fst
      (PTS.fst.add (PTS.const 1))).of_eq fun z => ?_
    unfold nextGuess
    cases decide (0 < z.2.length) <;> rfl
  have arg : Within M (fun q : Tick => volume q.1.code.N q.2.1 + csize q) (fun q => q.2.1) :=
    Within.of_pts k (fun _ => Nat.le_add_left _ _)
  exact (arg.pair trial).post choose

private theorem last_time (M : CostModel) (d : Bool) :
    Within M (fun q : Poset × ℕ => volume q.1.code.N q.2 + csize q)
      (fun q => (q.2,q.1.code.N,(Numeric.trial d q.1.code q.2).getD 0 [])) := by
  have p : PTS M fun q : Poset × ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have k : PTS M fun q : Poset × ℕ => q.2 := PTS.snd
  have run := Numeric.trial_time d p k
  have head : PTS M fun q : Poset × ℕ => (q.2,q.1.code.N) := k.pair (p.comp pts_N)
  have output : PTS M fun u : (ℕ × ℕ) × List Tape => (u.1.1,u.1.2,u.2.getD 0 []) :=
    PTS.fst.fst'.pair (PTS.fst.snd'.pair (PTS.getD' PTS.snd (PTS.const 0) []))
  have arg : Within M (fun q : Poset × ℕ => volume q.1.code.N q.2 + csize q)
      (fun q => (q.2,q.1.code.N)) := Within.of_pts head (fun _ => Nat.le_add_left _ _)
  exact (arg.pair run).post output

theorem input_time (M : CostModel) {s : Poset → ℕ} (le : ∀ p, p.code.N ≤ s p) :
    Within M s (fun p => p) := by
  have n : PolyIn (fun p : Poset => p.code.N) s := PolyIn.self.mono le
  have size := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  obtain ⟨u,h,t⟩ := (PTS.ident (M := M) (α := Poset)).1
  exact ⟨⟨u,h,PolyIn.comp (f := id) t size⟩,size⟩

theorem time (M : CostModel) (d : Bool) : Within M (effort d) (synthesize d) := by
  have start : Within M (effort d) (fun p => p) := input_time M fun _ => Nat.le_add_left _ _
  have n : PolyIn (fun p : Poset => p.code.N) (effort d) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have power : PolyIn (fun p => volume p.code.N (width d p)) (effort d) :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have k : PolyIn (width d) (effort d) :=
    (n.add (PolyIn.const 1)).mono fun p => (original_spec d p).1
  obtain ⟨t,scan,pt⟩ := Coded.seek_cost (ok := wins d) (stop := width d)
    (budget := fun p => volume p.code.N)
    ((pts_posetCode.comp pts_N).add (PTS.const 1)) (fun p => (wins_iff d p _).mpr le_rfl)
    (fun _ _ _ h => Nat.pow_le_pow_left (Nat.succ_le_succ h) _) (tick_time M d).1
  have hit : Within M (effort d) (winner d) := by
    refine ⟨⟨t,scan,PolyIn.comp (f := id) pt ((power.add k).add start.2)⟩,?_⟩
    exact (k.add (PolyIn.const 1)).mono fun p => by rw [csize_nat,winner_eq]
  have input := start.pair hit
  have win : PolyIn (fun p => volume p.code.N (winner d p)) (effort d) := by
    simpa only [winner_eq] using power
  exact input.comp (last_time M d) (win.add input.2)

end HasseJump.Clique.Search.Saturated
