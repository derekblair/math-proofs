import MathProofs.HasseJump.BagLeafJournal

/-! # Computing the predecessor table on the tree machine

Recompute the previous keys for each batch. This costs a polynomial
factor but needs no extra round parameter, memoization or random
access on the machine. Duplicate rows do not create extra choices.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
open HasseTreedepth Param
open Transfer (pts_member)

variable {M : CostModel} {α : Type} [DecidableEq α] {R : System α}
  {v : α} {vs : List α} {tag : α → ℕ} {i j : ℕ} {k l : Kids α}

theorem same_round (off : v ∉ (run R i).keys) (miss : v ∉ (run R j).keys)
    (m : v ∈ R.pool) (a : pick R (run R i).keys v = some k)
    (b : pick R (run R j).keys v = some l) : i = j ∧ k = l := by
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (miss (earlier R lt (enters m a))).elim
    · exact eq
    exact (off (earlier R gt (enters m b))).elim
  subst j
  exact ⟨rfl,Option.some.inj (a.symm.trans b)⟩

theorem journal_unique {xs ys : List ℕ}
    (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y) (pool : vs.toFinset = R.pool)
    (a : (tag v,xs) ∈ (journal (encode R tag vs)).flatten)
    (b : (tag v,ys) ∈ (journal (encode R tag vs)).flatten) : xs = ys := by
  obtain ⟨_,_,m,h,_,u,rfl⟩ := (journal_iff inj pool).mp a
  obtain ⟨_,_,_,g,_,w,rfl⟩ := (journal_iff inj pool).mp b
  exact congrArg (children tag) (same_round h g (pool ▸ List.mem_toFinset.mpr m) u w).2

theorem pts_fresh : PTS M fun q : List ℕ × Line => fresh q.1 q.2 :=
  (pts_member PTS.fst PTS.snd.fst').not'.and' pts_accepts

theorem pts_record : PTS M fun q : List ℕ × Line => record q.1 q.2 := by
  have ok : PTS M fun q : (List ℕ × Line) × List ℕ =>
      q.2.all fun j => decide (j ∈ q.1.1) :=
    pts_allB PTS.snd (pts_member PTS.fst.fst'.fst' PTS.snd)
  have f : PTS M fun q : List ℕ × Line =>
      q.2.2.filter fun xs => xs.all fun j => decide (j ∈ q.1) :=
    PTS.filter₂ (P := fun q : List ℕ × Line => fun xs => xs.all fun j => decide (j ∈ q.1))
      PTS.snd.snd' ok
  exact PTS.snd.fst'.pair (PTS.getD' f (PTS.const 0) [])

theorem pts_batch : PTS M fun q : Table × List ℕ => batch q.1 q.2 := by
  have test : PTS M fun q : (Table × List ℕ) × Line => fresh q.1.2 q.2 :=
    (PTS.fst.snd'.pair PTS.snd).comp pts_fresh
  exact PTS.map₂ (F := fun q : Table × List ℕ => record q.2)
    (PTS.filter₂ (P := fun q : Table × List ℕ => fresh q.2) PTS.fst test)
    ((PTS.fst.snd'.pair PTS.snd).comp pts_record)

theorem pts_journal : PTS M journal :=
  PTS.map₂ (F := fun T : Table => fun d => batch T (evaluate T d))
    (PTS.range' (PTS.length' PTS.ident)) ((PTS.fst.pair pts_evaluate).comp pts_batch)

theorem journal_time (M : CostModel) :
    ∃ τ, M.Runs journal τ ∧ PolyIn τ csize := (pts_journal (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
