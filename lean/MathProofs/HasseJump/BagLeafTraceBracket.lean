import MathProofs.HasseJump.BagLeafCompress
import MathProofs.HasseJump.Cost

/-! # Tree-machine tests for the first shortening of a load word -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Profile

variable {M : CostModel} {X : Type} [Code X] {w : X → List ℕ} {i j : X → ℕ}

def between (a z b : ℕ) :=
  (decide (a ≤ z) && decide (z ≤ b)) || (decide (b ≤ z) && decide (z ≤ a))

def inside (w : List ℕ) (i j t : ℕ) :=
  !(decide (i ≤ t)) || (!(decide (t ≤ j)) || between (w.getD i 0) (w.getD t 0) (w.getD j 0))

def testPair (w : List ℕ) (i j : ℕ) :=
  decide (i < j) && (decide (j < w.length) &&
    ((decide (i+1 < j) || decide (w.getD i 0 = w.getD j 0)) &&
    (List.range w.length).all (inside w i j)))

theorem testPair_eq (w : List ℕ) (i j : ℕ) : testPair w i j = decide (bracket w i j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [testPair,bracket,inside,between,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    ← imp_iff_not_or]

theorem pts_testPair (a : PTS M w) (b : PTS M i) (c : PTS M j) :
    PTS M fun q => testPair (w q) (i q) (j q) := by
  have l := PTS.getD' a b 0
  have r := PTS.getD' a c 0
  have z : PTS M fun q : X × ℕ => (w q.1).getD q.2 0 := PTS.getD' (pts_up a) PTS.snd 0
  have ok : PTS M fun q : X × ℕ => inside (w q.1) (i q.1) (j q.1) q.2 :=
    (PTS.le' (pts_up b) PTS.snd).not'.or' ((PTS.le' PTS.snd (pts_up c)).not'.or'
      (((PTS.le' (pts_up l) z).and' (PTS.le' z (pts_up r))).or'
        ((PTS.le' (pts_up r) z).and' (PTS.le' z (pts_up l)))))
  exact (PTS.lt' b c).and' ((PTS.lt' c (PTS.length' a)).and'
    (((PTS.lt' (b.add (PTS.const 1)) c).or' (PTS.eq' l r)).and'
      (pts_allB (PTS.range' (PTS.length' a)) ok)))

theorem pts_choices : PTS M Profile.choices := by
  have ids : PTS M fun w : List ℕ => List.range w.length := PTS.range' (PTS.length' PTS.ident)
  have ps : PTS M fun w : List ℕ =>
      (List.range w.length).flatMap fun i => (List.range w.length).map fun j => (i,j) :=
    PTS.flatMap₂ (F := fun (w : List ℕ) (i : ℕ) => (List.range w.length).map fun j => (i,j))
      ids (PTS.map₂ (F := fun (q : List ℕ × ℕ) (j : ℕ) => (q.2,j))
        (pts_up ids) (PTS.fst.snd'.pair PTS.snd))
  exact PTS.filter₂ (P := fun w (p : ℕ × ℕ) => decide (bracket w p.1 p.2)) ps
    ((pts_testPair PTS.fst PTS.snd.fst' PTS.snd.snd').of_eq fun _ => (testPair_eq _ _ _).symm)

theorem pts_prefix (a : PTS M w) (b : PTS M i) : PTS M fun q => (w q).take (i q) := by
  have count : PTS M fun q => min (i q) (w q).length := by
    refine (PTS.ite (PTS.le' b (PTS.length' a)).1 b (PTS.length' a)).of_eq fun q => ?_
    split
    · exact min_eq_left ‹_›
    exact min_eq_right (le_of_not_ge ‹_›)
  refine (PTS.map₂ (F := fun q j => (w q).getD j 0) (PTS.range' count)
    (PTS.getD' (pts_up a) PTS.snd 0)).of_eq fun q => ?_
  apply List.ext_getElem
  · simp
  intro j h k
  rw [List.getElem_map,List.getElem_range,List.getElem_take,
    List.getD_eq_getElem _ _ (by simp at k; omega)]

theorem pts_suffix (a : PTS M w) (b : PTS M i) : PTS M fun q => (w q).drop (i q) := by
  refine (PTS.map₂ (F := fun q j => (w q).getD (i q+j) 0)
    (PTS.range' ((PTS.length' a).sub b))
    (PTS.getD' (pts_up a) ((pts_up b).add PTS.snd) 0)).of_eq fun q => ?_
  apply List.ext_getElem
  · simp
  intro j h k
  rw [List.getElem_map,List.getElem_range,List.getElem_drop,
    List.getD_eq_getElem _ _ (by simp at k; omega)]

theorem pts_shorten (a : PTS M w) (b : PTS M i) (c : PTS M j) :
    PTS M fun q => shorten (w q) (i q) (j q) := by
  have l := PTS.getD' a b 0
  have r := PTS.getD' a c 0
  have block := PTS.ite (PTS.lt' (b.add (PTS.const 1)) c).1
    (PTS.cons' l (PTS.cons' r (PTS.const []))) (PTS.cons' l (PTS.const []))
  exact PTS.append' (PTS.append' (pts_prefix a b) block) (pts_suffix a (c.add (PTS.const 1)))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
