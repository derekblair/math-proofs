import MathProofs.HasseJump.GridCounter

/-! # Reading just the optimal score

The unpadded answer is bounded by the number of blocks, even on a no
instance. Thus a comparison after the oracle call has a parameter-only
cost. There is no need for an oracle that already compares scores.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param SignedDecisions
open WeightedCNF (sum_time)

private local instance site_dec (k n : ℕ) :
    DecidableRel (α := Site k n) (β := Site k n) (order k n).code.rel :=
  fun a b => inferInstanceAs (Decidable (wireBit k n a.val b.val = true))

private local instance site_strict (k n : ℕ) :
    IsStrictOrder (Site k n) (order k n).code.rel := (order k n).isPoset

theorem ceiling (g : GraphCode) (k : ℕ) (pad neg : Bool) :
    best (query pad neg (g,k)) ≤ blocks k := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  obtain ⟨S,ok,eq,_⟩ := clipped_optimum (weight g k pad neg) (order k g.m).code.rel
  have h := score_bound (wiring k g.m) (rewards g k pad neg) ok
  rw [eq,show Fintype.card (Block k) = blocks k from Fintype.card_fin _] at h
  exact Int.ofNat_le.mp h

theorem actual (g : GraphCode) (k : ℕ) (neg : Bool)
    {S : Selection (Site k g.m)}
    (win : S ∈ winners (weight g k true neg) (order k g.m).code.rel)
    {u : List (Site k g.m)} (m : u ∈ exts (order k g.m).code.rel Finset.univ)
    (sub : ∀ a c, S a c = true → selOf (order k g.m).code.rel (posUnder u) a c = true) :
    selOf (order k g.m).code.rel (posUnder u) = S := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  have full := (winner_quota block val side forward (order k g.m).code.rel
    (weight g k true neg) (test (rule g k true)) (wiring k g.m) (rewards g k true neg)
    onto (forward_rank k) S win).mpr (available g k)
  exact exact_bumps (wiring k g.m) (rewards g k true neg) (forward_rank k)
    (Active.winner_legal win).1 full.ge m sub

variable {M : CostModel} {d : Bool}

theorem decide_value (h : FPTComputable M (byPalette d) best) : FPT M clique := by
  let f := query false false
  let z := fun q : GraphCode × ℕ => blocks q.2
  have build : PTS M f := pts_query false false
  have limit : PTS M z := by unfold z blocks; pts
  obtain ⟨t,run,a,e,le⟩ := h
  obtain ⟨c,j,sz⟩ := PolyIn.comp (f := id) build.2 polyIn_csize_clique
  have call : FPTBound clique.toParameterized (fun q => t (f q)) :=
    ⟨fun k => Param.sup a (4 * blocks k + 1) * (c+1)^e,j*e,fun q =>
      (le (f q)).trans (query_bound a e (width_bound d q.2 q.1.m) (sz q))⟩
  have cmp : FPTBound clique.toParameterized (fun q => Op.cost (best (f q)) (z q)) := by
    refine ⟨fun k => (blocks k + blocks k + 1)^2,0,fun q => ?_⟩
    rw [pow_zero,Nat.mul_one]
    exact (Op.cost_le _ _).trans (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.add_le_add_right (ceiling q.1 q.2 false false) _)) _)
  obtain ⟨_,make,hm⟩ := FPTComputable.of_pt (P := clique.toParameterized) build.1 polyIn_csize_clique
  obtain ⟨_,quota,hq⟩ := FPTComputable.of_pt (P := clique.toParameterized) limit.1 polyIn_csize_clique
  exact ⟨fun q => decide (best (f q) = z q),fun q =>
    decide_eq_true_iff.trans ((optimal q.1 q.2 false false).trans (board_iff q.1 q.2)),
    _,M.comp (M.pair (M.comp make run) quota) M.beq,sum_time (sum_time (sum_time hm call) hq) cmp⟩

theorem collapse_value (h : FPTComputable M (byPalette d) best) :
    ∀ P, W1 M P → FPT M P := by
  intro P hp
  obtain ⟨r⟩ := w1Hard_clique M P hp
  exact r.fpt (decide_value h)

end HasseJump.Clique.Grid
