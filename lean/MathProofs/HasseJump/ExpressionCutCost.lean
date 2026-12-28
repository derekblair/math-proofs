import MathProofs.HasseJump.ExpressionCutRun

/-! # Charging a trial of the two cut budgets on an arbitrary order -/

namespace HasseJump.Clique.Search.Cuts.Numeric
open HasseTreedepth Param
open Frontier (pts_assignments)
open Frontier.Transfer (pts_member)
open Frontier.Transfer.Traversal (fold_ticks)

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset}
  {K B : A → ℕ} {X D : A → Masks} {S W : A → List ℕ}

theorem pts_listed (xs : PTS M X) (s : PTS M S) :
    PTS M fun a => listed (X a) (S a) :=
  pts_anyB xs (pts_eqN (pts_up s) PTS.snd)

variable (d : Bool)

theorem pts_pairBit (p : PTS M P) (b : PTS M B) (old : PTS M D)
    (s : PTS M S) (w : PTS M W) :
    PTS M fun a => pairBit d (P a) (B a) (D a) (S a) (W a) := by
  have bit : PTS M fun q : A × ℕ => decide (q.2 ∈ W q.1) := pts_member (pts_up w) PTS.snd
  have l : PTS M fun a => takeIn (S a) (W a) :=
    PTS.filter₂ (P := fun a i => decide (i ∈ W a)) s bit
  have r : PTS M fun a => takeOut (S a) (W a) :=
    PTS.filter₂ (P := fun a i => !decide (i ∈ W a)) s bit.not'
  have u := (p.pair l).comp (pts_count d)
  have v := (p.pair r).comp (pts_count d)
  exact (PTS.lt' (PTS.const 0) (PTS.length' l)).and'
    ((PTS.lt' (PTS.const 0) (PTS.length' r)).and'
      ((pts_listed old l).and' ((pts_listed old r).and' (PTS.le' (u.add v) b))))

theorem pts_keep (p : PTS M P) (k : PTS M K) (b : PTS M B)
    (old : PTS M D) (s : PTS M S) :
    PTS M fun a => keep d (P a) (K a) (B a) (D a) (S a) := by
  have bit : PTS M fun a => (D a).any (pairBit d (P a) (B a) (D a) (S a)) :=
    pts_anyB old (pts_pairBit d (pts_up p) (pts_up b) (pts_up old) (pts_up s) PTS.snd)
  exact (PTS.le' ((p.pair s).comp (pts_count d)) k).and'
    ((PTS.le' (PTS.length' s) (PTS.const 1)).or' bit)

theorem pts_update (p : PTS M P) (k : PTS M K) (b : PTS M B)
    (xs : PTS M X) (old : PTS M D) :
    PTS M fun a => update d (P a) (K a) (B a) (X a) (D a) :=
  PTS.filter₂ (P := fun a => keep d (P a) (K a) (B a) (D a)) xs
    (pts_keep d (pts_up p) (pts_up k) (pts_up b) (pts_up old) PTS.snd)

private theorem filtered (f : List ℕ → Bool) (xs : Masks) : csize (xs.filter f) ≤ csize xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.filter_cons,csize_cons]
    split
    · rw [csize_cons]
      omega
    · omega

theorem run_size (p : Poset) (k b t : ℕ) :
    csize (run d p k b t) ≤ csize (bank p.code.N) + 1 := by
  cases t with
  | zero => simp [run]
  | succ t =>
    rw [run,Function.iterate_succ_apply',update]
    exact (filtered _ _).trans (Nat.le_succ _)

theorem pts_test (p : PTS M P) (k : PTS M K) (b : PTS M B)
    (power : PolyIn (fun a => 3^(P a).code.N) csize) :
    PTS M fun a => test (Profiles.target d (P a)) (K a) (B a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have keys := pts_assignments (PTS.range' n) (by simpa only [List.length_range] using power)
  have xs : PTS M fun a => bank (P a).code.N :=
    PTS.map₂ (F := fun _ (u : List ℕ × List ℕ) => u.1) keys PTS.snd.fst'
  have op : PTS M fun q : A × Masks × ℕ =>
      update d (P q.1) (K q.1) (B q.1) (bank (P q.1).code.N) q.2.1 :=
    pts_update d (pts_up p) (pts_up k) (pts_up b) (pts_up xs) PTS.snd.fst'
  have ticks := PTS.range' (n.add (PTS.const 1))
  have machine : PTS M fun a => run d (P a) (K a) (B a) ((P a).code.N+1) := by
    refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks (xs.2.add (PolyIn.const 1)) ?_).of_eq
      fun a => ?_
    · intro a i _
      change csize (((List.range ((P a).code.N+1)).take i).foldl
        (fun z _ => update d (P a) (K a) (B a) (bank (P a).code.N) z) []) ≤ _
      rw [fold_ticks]
      exact run_size d (P a) (K a) (B a) _
    · change run d (P a) (K a) (B a) ((P a).code.N+1) =
        (List.range ((P a).code.N+1)).foldl
          (fun z _ => update d (P a) (K a) (B a) (bank (P a).code.N) z) []
      rw [fold_ticks,List.length_range,run]
  exact (pts_listed machine (PTS.range' n)).of_eq fun a => (probe_eq d (P a) (K a) (B a)).symm

end HasseJump.Clique.Search.Cuts.Numeric
