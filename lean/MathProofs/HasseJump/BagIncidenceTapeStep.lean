import MathProofs.HasseJump.BagIncidenceTape

/-! # Cost of one stack transition on arbitrary numerical data -/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param
open Transfer (pts_member)
open Transfer.Traversal (pts_tail pts_switch)

variable {A : Type} [Code A] {M : CostModel}
  {P : A → Poset} {F : A → Saved} {S B D E : A → List ℕ} {N Z : A → ℕ}

theorem pts_least (s : PTS M S) : PTS M fun i => least (S i) :=
  pts_maxList (PTS.filter₂ (P := fun i x => (S i).all fun y => decide (x ≤ y)) s
    (pts_allB (pts_up s) (PTS.le' PTS.fst.snd' PTS.snd)))

theorem pts_clean (n : PTS M N) (b : PTS M B) : PTS M fun i => clean (N i) (B i) :=
  PTS.filter₂ (P := fun i x => decide (x ∈ B i)) (PTS.range' n) (pts_member (pts_up b) PTS.snd)

theorem pts_difference (n : PTS M N) (s : PTS M S) (d : PTS M D) :
    PTS M fun i => difference (N i) (S i) (D i) :=
  PTS.filter₂ (P := fun i x => decide (x ∈ S i) && !decide (x ∈ D i)) (PTS.range' n)
    ((pts_member (pts_up s) PTS.snd).and' (pts_member (pts_up d) PTS.snd).not')

theorem pts_extend (n : PTS M N) (z : PTS M Z) (e : PTS M E) :
    PTS M fun i => extend (N i) (Z i) (E i) :=
  PTS.filter₂ (P := fun i x => decide (x = Z i) || decide (x ∈ E i)) (PTS.range' n)
    ((PTS.eq' PTS.snd (pts_up z)).or' (pts_member (pts_up e) PTS.snd))

theorem pts_region (p : PTS M P) (s : PTS M S) (b : PTS M B) :
    PTS M fun i => region (P i) (S i) (B i) := by
  have idAt := (p.pair (b.pair (pts_least s))).comp Slices.pts_label
  have here : PTS M fun q : A × ℕ => Slices.label (P q.1) (B q.1) q.2 :=
    ((pts_up p).pair ((pts_up b).pair PTS.snd)).comp Slices.pts_label
  exact PTS.filter₂ (P := fun i x => !decide (x ∈ B i) &&
      decide (Slices.label (P i) (B i) x = Slices.label (P i) (B i) (least (S i))))
    (PTS.range' ((p.comp pts_posetCode).comp pts_N))
    ((pts_member (pts_up b) PTS.snd).not'.and' (PTS.eq' here (pts_up idAt)))

theorem pts_boundary (p : PTS M P) (d : PTS M D) (b : PTS M B) :
    PTS M fun i => boundary (P i) (D i) (B i) := by
  have near : PTS M fun q : (A × ℕ) × ℕ => Pairs.edge (P q.1.1) q.2 q.1.2 :=
    Pairs.pts_edge (pts_up (pts_up p)) PTS.snd PTS.fst.snd'
  exact PTS.filter₂ (P := fun i y => decide (y ∈ B i) && (D i).any fun x => Pairs.edge (P i) x y)
    (PTS.range' ((p.comp pts_posetCode).comp pts_N))
    ((pts_member (pts_up b) PTS.snd).and' (pts_anyB (pts_up d) near))

theorem pts_clique (p : PTS M P) (m : PTS M F) (s : PTS M S) :
    PTS M fun i => clique (P i) (F i) (S i) := by
  have pair : PTS M fun q : (A × ℕ) × ℕ => edge (P q.1.1) (F q.1.1) q.1.2 q.2 :=
    Coded.pts_edge (pts_up (pts_up p)) (pts_up (pts_up m)) PTS.fst.snd' PTS.snd
  exact pts_allB s (pts_allB (pts_up s) pair)

theorem pts_pivots (p : PTS M P) (m : PTS M F) (d : PTS M D) (e : PTS M E) :
    PTS M fun i => pivots (P i) (F i) (D i) (E i) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have c : PTS M fun q : A × ℕ => extend (P q.1).code.N q.2 (E q.1) :=
    pts_extend (pts_up n) PTS.snd (pts_up e)
  exact PTS.filter₂ (P := fun i z => decide (z ∈ D i) &&
      clique (P i) (F i) (extend (P i).code.N z (E i))) (PTS.range' n)
    ((pts_member (pts_up d) PTS.snd).and' (pts_clique (pts_up p) (pts_up m) c))

theorem pts_visit {J : A → Job} {L : A → List Job} {W : A → BagTree.Tape}
    (p : PTS M P) (m : PTS M F) (j : PTS M J) (rest : PTS M L) (out : PTS M W) :
    PTS M fun i => visit (P i) (F i) (J i) (L i) (W i) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have s := j.snd'.fst'
  have b := j.snd'.snd'
  have d := pts_region p s b
  have e := pts_boundary p d b
  have v := pts_pivots p m d e
  have z := pts_least v
  have a := pts_clean n b
  have k := j.fst'.sub (PTS.const 1)
  have right := k.pair ((pts_difference n s d).pair a)
  have left := k.pair ((pts_difference n d (PTS.cons' z (PTS.const []))).pair (pts_extend n z e))
  have cap := (PTS.lt' (PTS.const 0) j.fst').and' (PTS.le' j.fst' (n.add (PTS.const 1)))
  have branch := (cap.and' (PTS.lt' (PTS.const 0) (PTS.length' s))).and'
    (PTS.lt' (PTS.const 0) (PTS.length' v))
  exact pts_switch branch
    ((PTS.cons' right (PTS.cons' left rest)).pair (PTS.cons' ((PTS.const false).pair a) out))
    (rest.pair (PTS.cons' ((PTS.const true).pair a) out))

theorem pts_tick {X : A → State} (p : PTS M P) (m : PTS M F) (s : PTS M X) :
    PTS M fun i => tick (P i) (F i) (X i) :=
  PTS.ite ((PTS.length' s.fst').beq (PTS.const 0)) s
    (pts_visit p m (PTS.getD' s.fst' (PTS.const 0) (0,[],[]))
      (pts_tail s.fst' (0,[],[])) s.snd')

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
