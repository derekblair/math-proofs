import MathProofs.HasseJump.LinearTape
import MathProofs.HasseJump.RealizationCost
import MathProofs.HasseJump.CertificateCost
import MathProofs.HasseJump.PatternCost

/-! # Charging the stable order and each linear-expression block

Refinement by the principal downsets of a total preorder implements
stable sorting even when many vertices start at the same time.
-/
namespace HasseJump.Clique.Sweep
open HasseTreedepth Param

variable {M : CostModel}

private theorem stable (c : ℕ → ℕ → Bool)
    (tr : ∀ a b d, c a b = true → c b d = true → c a d = true)
    (total : ∀ a b, (c a b || c b a) = true) (xs : List ℕ) (nd : xs.Nodup) :
    xs.mergeSort c = xs.foldl (Refinement.splitAtTest fun a x => c x a) xs := by
  let p := fun a x => c x a
  let ys := xs.mergeSort c
  have m : ys.Perm xs := List.mergeSort_perm _ _
  have n := m.nodup_iff.mpr nd
  have positions : ys.Pairwise (fun x y => ys.idxOf x < ys.idxOf y) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
    rw [n.idxOf_getElem _ hi,n.idxOf_getElem _ hj]
    exact lt
  let R := fun x y => c x y = true ∧ (c y x = true → ys.idxOf x < ys.idxOf y)
  have left : ys.Pairwise R := by
    have sorted := List.pairwise_mergeSort tr total xs
    refine List.pairwise_iff_forall_sublist.mpr fun h => ?_
    exact ⟨sorted.forall_sublist h,fun _ => positions.forall_sublist h⟩
  have r := Refinement.perm p xs xs
  refine List.Perm.eq_of_pairwise (le := R) ?_ left ?_ (m.trans r.symm)
  · intro x y _ _ h g
    exact False.elim ((h.2 g.1).asymm (g.2 h.1))
  · have pairs : xs.Pairwise (fun x y => [x,y].Sublist xs) :=
      List.pairwise_iff_forall_sublist.mpr fun h => h
    refine (Refinement.sorted p xs xs pairs).imp_of_mem ?_
    intro x y _ hy cmp
    have rev (yx : c y x = true) : ∀ a, p a x = true → p a y = true :=
      fun a => tr y x a yx
    have xy : c x y = true := by
      by_contra bad
      have either (a b : ℕ) : c a b = true ∨ c b a = true := by
        simpa only [Bool.or_eq_true] using total a b
      have yx := (either x y).resolve_left bad
      have eq := (Refinement.monotone cmp (rev yx)).2 y (List.mem_reverse.mpr (r.mem_iff.mp hy))
      exact bad (eq.trans ((either y y).elim id id))
    refine ⟨xy,fun yx => ?_⟩
    have pair := (Refinement.monotone cmp (rev yx)).1
    exact positions.forall_sublist (List.pair_sublist_mergeSort tr total xy pair)

theorem pts_queue : PTS M fun q : ℕ × List ℕ => queue q.1 q.2 := by
  have l : PTS M fun q : ℕ × List ℕ => List.range q.1 := PTS.range' PTS.fst
  have cmp : PTS M fun z : (ℕ × List ℕ) × ℕ × ℕ =>
      decide (z.1.2.getD z.2.1 0 ≤ z.1.2.getD z.2.2 0) :=
    PTS.le' (PTS.getD' PTS.fst.snd' PTS.snd.fst' 0) (PTS.getD' PTS.fst.snd' PTS.snd.snd' 0)
  refine (Refinement.pts_sort (p := fun (q : ℕ × List ℕ) a x =>
    decide (q.2.getD a 0 ≤ q.2.getD x 0)) cmp l l).of_eq fun q => ?_
  refine stable (fun x y => decide (q.2.getD y 0 ≤ q.2.getD x 0)) ?_ ?_
    (List.range q.1) List.nodup_range
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ a b => b.trans a
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _

variable {A : Type} [Code A] {P : A → PosetCode} {C X : A → List ℕ} {V : A → ℕ}

private theorem pts_earlier (xs : PTS M X) (v : PTS M V) :
    PTS M fun a => earlier (X a) (V a) :=
  PTS.filter₂ (P := fun a x => decide ((X a).idxOf (V a) < (X a).idxOf x)) xs
    (PTS.lt' (pts_up (Certificate.pts_idx xs v)) (Certificate.pts_idx (pts_up xs) PTS.snd))

private theorem pts_neighbours (p : PTS M P) (cs : PTS M C) (v : PTS M V) (xs : PTS M X) :
    PTS M fun a => neighbours (P a) (C a) (V a) (X a) := by
  have out := PTS.filter₂ (P := fun a x => entry (rowsOf (P a).lt) (V a) x) xs
    (pts_entry (pts_up (p.comp pts_rowsOf)) (pts_up v) PTS.snd)
  have back := PTS.filter₂ (P := fun a x => entry (rowsOf (P a).lt) x (V a)) xs
    (pts_entry (pts_up (p.comp pts_rowsOf)) PTS.snd (pts_up v))
  have i := PTS.getD' cs v 0
  have j : PTS M fun z : A × ℕ => (C z.1).getD z.2 0 := PTS.getD' (pts_up cs) PTS.snd 0
  exact PTS.append'
    (PTS.map₂ (F := fun a x => ((C a).getD (V a) 0,(C a).getD x 0)) out ((pts_up i).pair j))
    (PTS.map₂ (F := fun a x => ((C a).getD x 0,(C a).getD (V a) 0)) back (j.pair (pts_up i)))

private theorem pts_block (p : PTS M P) (cs : PTS M C) (v : PTS M V) (xs : PTS M X) :
    PTS M fun a => block (P a) (C a) (V a) (X a) := by
  have i := PTS.getD' cs v 0
  have first := PTS.cons' ((PTS.const 3).pair (i.pair (PTS.const 0)))
    (PTS.cons' ((PTS.const 1).pair (i.pair v)) (PTS.const [(2,0,0)]))
  exact PTS.append' first (PTS.map₂ (F := fun (_ : A) (e : ℕ × ℕ) => (4,e.1,e.2))
    (Frontier.pts_reverse (pts_neighbours p cs v xs)) ((PTS.const 4).pair PTS.snd))

private theorem pts_write (p : PTS M P) (cs : PTS M C) (xs : PTS M X) :
    PTS M fun a => write (P a) (C a) (X a) :=
  PTS.cons' (PTS.const (0,0,0))
    (PTS.flatMap₂ (F := fun a v => block (P a) (C a) v (earlier (X a) v))
      (Frontier.pts_reverse xs)
      (pts_block (pts_up p) (pts_up cs) PTS.snd (pts_earlier (pts_up xs) PTS.snd)))

/-- The bound covers arbitrary numerical time and colour lists. -/
theorem pts_tape : PTS M fun x : PosetCode × List ℕ × List ℕ => tape x.1 x.2.1 x.2.2 :=
  pts_write PTS.fst PTS.snd.snd' (((PTS.fst.comp pts_N).pair PTS.snd.fst').comp pts_queue)

end HasseJump.Clique.Sweep
