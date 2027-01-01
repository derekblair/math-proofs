import MathProofs.HasseJump.BagProfileReview

/-! # The third verdict bit costs one bounded decision on any message -/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Review
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel} {d : Question → Bool} {b : ℕ → ℕ} {t : Question → ℕ}

theorem pts_prepare : PTS M prepare := by
  have P : PTS M fun z : Message × Solution => z.1.1 := PTS.fst.fst'
  have r : PTS M fun z : Message × Solution => z.1.2.2.2.1 :=
    PTS.fst.snd'.snd'.snd'.fst'
  have g : PTS M fun z : Message × Solution => z.2.2.1 := PTS.snd.snd'.fst'
  have k := PTS.cond' (PTS.le' r ((PTS.const 5).mul (g.add (PTS.const 1))))
    ((r.sub (PTS.const 3)).add (PTS.const 2)) (PTS.const 2)
  exact (k.pair (P.comp pts_target)).pair (pts_assess.pair
    ((PTS.le' r (P.comp pts_local)).pair (PTS.le' (PTS.const 3) r)))

theorem pts_finish : PTS M finish := by
  have v : PTS M fun z : Bool × Flags => z.2.1 := PTS.snd.fst'
  have small : PTS M fun z : Bool × Flags => z.2.2.1 := PTS.snd.snd'.fst'
  have large : PTS M fun z : Bool × Flags => z.2.2.2 := PTS.snd.snd'.snd'
  exact v.pair (v.fst'.and' (small.or' (large.and' PTS.fst.not')))

theorem useReply_time (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (useReply d) u ∧ PolyIn u (fun q => b q.1.1 + csize q) := by
  let scale := fun q : Request => b q.1.1 + csize q
  let reply := fun q : Request => (d q.1,q.2)
  have raw : PolyIn csize scale := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have fee : PolyIn (fun q : Request => b q.1.1) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have flags : PTS M fun q : Request => q.2 := PTS.snd
  have small : SizePoly reply := SizePoly.pair (SizePoly.bool (fun q : Request => d q.1)) flags.2
  obtain ⟨i,left⟩ := M.fst (α := Question) (β := Flags)
  obtain ⟨j,right⟩ := M.snd (α := Question) (β := Flags)
  obtain ⟨_,post,hp⟩ := (pts_finish (M := M)).1
  have ask := PolyIn.comp (f := fun q : Request => q.1) cost (fee.add (raw.mono csize_fst_le))
  have tail := PolyIn.comp (f := reply) hp (PolyIn.comp (f := id) small raw)
  exact ⟨_,M.comp (f := fun q : Request => (d q.1,q.2)) (g := finish)
      (M.pair (M.comp (f := fun q : Request => q.1) left run) right) post,
    (((PolyIn.const i).add ask).add (PolyIn.const j)).add tail⟩

/-- The parameter allowance never uses the untrusted width or guess. -/
theorem check_time (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.1 + csize q)) :
    ∃ u, M.Runs (check d) u ∧ PolyIn u (fun x =>
      let w := treewidth (HasseAdj x.1.code.rel)
      Q (universeIndex w) + (b (5*(w+1)) + csize x)) := by
  let w := fun x : Message => treewidth (HasseAdj x.1.code.rel)
  let U := fun x : Message => Q (universeIndex (w x))
  let scale := fun x : Message => U x + (b (5*(w x+1)) + csize x)
  let pre := fun x : Message => prepare (x,solution x.1)
  have raw : PolyIn csize scale := PolyIn.self.mono fun x => by unfold scale; omega
  have fee : PolyIn (fun x => b (pre x).1.1) scale :=
    PolyIn.self.mono fun x => (mono (budget_bound x.1 x.2).2).trans
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have param : PolyIn U scale := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have src : PolyIn (fun x : Message => csize x.1) scale := raw.mono csize_fst_le
  have pair : PolyIn (fun x : Message => csize (x,solution x.1)) scale := by
    change PolyIn (fun x : Message => csize x + csize (solution x.1) + 1) scale
    exact (raw.add (PolyIn.comp (f := fun x : Message => x.1) solution_sizePoly src)).add
      (PolyIn.const 1)
  have size := PolyIn.comp (f := fun x : Message => (x,solution x.1)) (pts_prepare (M := M)).2 pair
  obtain ⟨_,C,E,setup,lim⟩ := review_time (pts_prepare (M := M))
  have product := (param.add (PolyIn.const 1)).mul (raw.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^E) id :=
    ⟨C,E,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have start := (PolyIn.comp (f := fun x => (U x+1)*(csize x+1)) power product).mono lim
  obtain ⟨_,answer,ha⟩ := useReply_time run cost
  exact ⟨_,M.comp (f := fun x : Message => prepare (x,solution x.1)) (g := useReply d)
      setup answer,start.add (PolyIn.comp (f := pre) ha (fee.add size))⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Review
