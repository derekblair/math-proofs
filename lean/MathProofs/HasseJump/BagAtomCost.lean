import MathProofs.HasseJump.BagAtomMinimum

/-! # Cost of the cut tests and local word lists -/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Transfer.Traversal
open Transfer (pts_member)

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset}
  {S C : A → List ℕ} {X L : A → ℕ}

theorem pts_short (p : PTS M P) (d : ℕ) :
    PTS M fun a => Slices.rows (P a).code.N d := by
  have n := (p.comp pts_posetCode).comp pts_N
  exact Slices.pts_rows n (PTS.const d)
    (((n.add (PTS.const 1)).pow d).2.mono fun _ => by rw [csize_nat]; exact Nat.le_succ _)

theorem pts_completeBit (p : PTS M P) (c : PTS M C) :
    PTS M fun a => completeBit (P a) (C a) := by
  have edge : PTS M fun q : (A × ℕ) × ℕ => Pairs.edge (P q.1.1) q.1.2 q.2 :=
    Pairs.pts_edge (pts_up (pts_up p)) PTS.fst.snd' PTS.snd
  exact pts_allB c (pts_allB (pts_up c) ((PTS.eq' PTS.fst.snd' PTS.snd).or' edge))

theorem pts_cuts (p : PTS M P) : PTS M fun a => cuts (P a) :=
  PTS.filter₂ (P := fun a => completeBit (P a)) (pts_short p 2)
    (pts_completeBit (pts_up p) PTS.snd)

theorem pts_fitsCut (p : PTS M P) (s : PTS M S) (x : PTS M X) (c : PTS M C) :
    PTS M fun a => fitsCut (P a) (S a) (X a) (C a) := by
  have here := (p.pair (c.pair x)).comp Slices.pts_label
  have there : PTS M fun q : A × ℕ => Slices.label (P q.1) (C q.1) q.2 :=
    ((pts_up p).pair ((pts_up c).pair PTS.snd)).comp Slices.pts_label
  have inside : PTS M fun q : A × ℕ => decide (q.2 ∈ C q.1) := pts_member (pts_up c) PTS.snd
  exact (pts_member c x).or' ((pts_anyB s inside.not').and'
    (pts_allB s (inside.or' (PTS.eq' (pts_up here) there))))

theorem pts_fits (p : PTS M P) (s : PTS M S) (x : PTS M X) :
    PTS M fun a => fits (P a) (S a) (X a) :=
  pts_allB (pts_cuts p) (pts_fitsCut (pts_up p) (pts_up s) (pts_up x) PTS.snd)

theorem pts_members (p : PTS M P) (l : PTS M L) (s : PTS M S) :
    PTS M fun a => members (P a) (L a) (S a) :=
  PTS.filter₂ (P := fun a i => fits (P a) (S a) i && !Pairs.omitBit (P a) (L a) i)
    (PTS.range' ((p.comp pts_posetCode).comp pts_N))
    ((pts_fits (pts_up p) (pts_up s) PTS.snd).and'
      (Pairs.pts_omitBit (pts_up p) (pts_up l) PTS.snd).not')

theorem pts_largest (p : PTS M P) (l : PTS M L) :
    PTS M fun a => largest (P a) (L a) :=
  pts_maxList (PTS.map₂ (F := fun a s => (members (P a) (L a) s).length)
    (pts_short p 3) (PTS.length' (pts_members (pts_up p) (pts_up l) PTS.snd)))

theorem pts_options (p : PTS M P) (l : PTS M L)
    (power : PolyIn (fun x => (largest (P x) (L x)+2)^(L x+1)) csize) :
    PTS M fun x => options (P x) (L x) := by
  let Y := (A × List ℕ) × ℕ
  have n := (p.comp pts_posetCode).comp pts_N
  have ids := PTS.range' (n.add (PTS.const 1))
  have letters : PTS M fun q : Y => q.2 :: members (P q.1.1) (L q.1.1) q.1.2 :=
    PTS.cons' PTS.snd (pts_members (pts_up (pts_up p)) (pts_up (pts_up l)) PTS.fst.snd')
  have allowance : PolyIn (fun q : Y => (largest (P q.1.1) (L q.1.1)+2)^(L q.1.1+1)) csize :=
    PolyIn.comp (f := fun q : Y => q.1.1) power (show PTS M (fun q : Y => q.1.1) from PTS.fst.fst').2
  have ws := District.pts_words letters (pts_up (pts_up (l.add (PTS.const 1))))
    (allowance.mono fun q => Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.succ_le_succ (any_length (P q.1.1) (L q.1.1) q.1.2))) _)
  let f := fun a s i => District.words (i :: members (P a) (L a) s) (L a+1)
  exact PTS.flatMap₂ (F := fun a s => (List.range ((P a).code.N+1)).flatMap (f a s))
    (pts_short p 3) (PTS.flatMap₂ (F := fun q : A × List ℕ => f q.1 q.2) (pts_up ids) ws)

theorem pts_keys (p : PTS M P) (l : PTS M L)
    (power : PolyIn (fun x => (largest (P x) (L x)+2)^(L x+1)) csize) :
    PTS M fun x => keys (P x) (L x) :=
  District.pts_panel p (pts_options p l power)

end HasseJump.Frontier.Exact.Atoms
