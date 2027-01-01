import MathProofs.HasseJump.ExpressionCoreTraceCount
import MathProofs.HasseJump.ExpressionProbeBatchTime

/-! # Polynomial cost in the cap, even on invalid trace lists -/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Frontier.Transfer
open Cuts.Numeric (Masks takeOut)

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset} {J B X : A → ℕ}
  {T W : A → List ℕ} {S : A → State} {H : A → Hint}

theorem pts_test (p : PTS M P) (j : PTS M J) (t : PTS M T) (w : PTS M W) :
    PTS M fun a => test (P a) (J a) (T a) (W a) :=
  PTS.le' ((p.pair (t.pair w)).comp Probe.Table.pts_minimum) j

theorem pts_add (n : PTS M J) (w : PTS M W) (x : PTS M X) :
    PTS M fun a => add (J a) (W a) (X a) :=
  Frontier.pts_listing (PTS.range' n) (PTS.append' w (PTS.cons' x (PTS.const [])))

theorem pts_seed (p : PTS M P) (j : PTS M J) (h : PTS M H) :
    PTS M fun a => seed (P a) (J a) (H a) :=
  h.fst'.pair (PTS.filter₂ (P := fun a => test (P a) (J a) (H a).1)
    (PTS.cons' h.snd' (PTS.const [])) (pts_test (pts_up p) (pts_up j) (pts_up h.fst') PTS.snd))

private theorem pts_unique : PTS M fun l : Masks => l.dedup := by
  have eq (x y : List ℕ) : eqN x y = true ↔ id x = id y := eqN_iff x y
  refine (CountProgram.Distinct.pts_keep eqN (pts_eqN PTS.fst PTS.snd)).of_eq fun xs => ?_
  simpa only [List.map_id] using (CountProgram.Distinct.decode eqN id eq xs).symm

theorem pts_step (p : PTS M P) (j : PTS M J) (b : PTS M B) (s : PTS M S) (x : PTS M X) :
    PTS M fun a => step (P a) (J a) (B a) (S a) (X a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have t := pts_add n s.fst' x
  have ext := PTS.map₂ (F := fun a w => add (P a).code.N w (X a)) s.snd'
    (pts_add (pts_up n) PTS.snd (pts_up x))
  have rows : PTS M fun a => branch (P a) (J a) (S a) (X a) :=
    (PTS.filter₂ (P := fun a => test (P a) (J a) (add (P a).code.N (S a).1 (X a)))
      (PTS.append' s.snd' ext) (pts_test (pts_up p) (pts_up j) (pts_up t) PTS.snd)).comp pts_unique
  exact t.pair (PTS.cond' (PTS.le' (PTS.length' rows) b) rows (PTS.const []))

private theorem add_size (n : ℕ) (w : List ℕ) (x : ℕ) :
    csize (add n w x) ≤ listBudget n n := by
  apply listBudget_bound
  · exact (List.length_filter_le _ _).trans_eq List.length_range
  intro i hi
  rw [csize_nat]
  exact List.mem_range.mp (List.mem_filter.mp hi).1

private theorem size (p : Poset) (j b : ℕ) (h : Hint) (xs : List ℕ) :
    let r := csize h + listBudget p.code.N p.code.N
    csize (xs.foldl (step p j b) (seed p j h)) ≤ r + listBudget (b+1) r + 1 := by
  let r := csize h + listBudget p.code.N p.code.N
  have lim (w x) : csize (add p.code.N w x) ≤ r :=
    (add_size _ w x).trans (Nat.le_add_left _ _)
  let Fit (s : State) := csize s.1 ≤ r ∧ s.2.length ≤ b+1 ∧ ∀ w ∈ s.2, csize w ≤ r
  have bound : Fit (xs.foldl (step p j b) (seed p j h)) := by
    induction xs using List.reverseRecOn with
    | nil =>
      refine ⟨(csize_fst_le h).trans (Nat.le_add_right _ _),
        (List.length_filter_le _ _).trans (Nat.succ_le_succ (Nat.zero_le _)),?_⟩
      intro w m
      rw [List.mem_singleton.mp (List.mem_filter.mp m).1]
      exact (csize_snd_le h).trans (Nat.le_add_right _ _)
    | append_singleton xs x ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      generalize xs.foldl (step p j b) (seed p j h) = s at ih ⊢
      refine ⟨lim _ _,?_⟩
      simp only [step]
      cases e : decide ((branch p j s x).length ≤ b) with
      | false => simp
      | true =>
        refine ⟨Nat.le_succ_of_le (of_decide_eq_true e),?_⟩
        intro w m
        simp only [Bool.cond_true,branch,List.mem_dedup,List.mem_filter,List.mem_append,
          List.mem_map] at m
        rcases m.1 with old | ⟨u,_,rfl⟩
        · exact ih.2.2 w old
        exact lim _ _
  rw [csize_prod]
  exact Nat.add_le_add_right (Nat.add_le_add bound.1 (listBudget_bound bound.2.1 bound.2.2)) _

theorem pts_enumerate (p : PTS M P) (j : PTS M J) (b : PTS M B) (h : PTS M H) :
    PTS M fun a => enumerate (P a) (J a) (B a) (H a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have u : PolyIn (fun a => (P a).code.N) csize := n.2.mono fun _ => by simp
  have v : PolyIn (fun a => B a + 1) csize := b.2.mono fun _ => by rw [csize_nat]
  have r := h.2.add (((u.mul u).add u).add (PolyIn.const 1))
  have cap := (r.add (((v.mul r).add v).add (PolyIn.const 1))).add (PolyIn.const 1)
  have op : PTS M fun q : A × State × ℕ => step (P q.1) (J q.1) (B q.1) q.2.1 q.2.2 :=
    pts_step (pts_up p) (pts_up j) (pts_up b) PTS.snd.fst' PTS.snd.snd'
  exact (pts_foldl_gen op PTS.ident (pts_seed p j h)
    (Probe.Numeric.pts_takeOut (PTS.range' n) h.fst') cap
    (fun a _ _ => size (P a) (J a) (B a) (H a) _)).snd'

end HasseJump.Clique.Search.Cores.Traces
