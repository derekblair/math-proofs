import MathProofs.HasseJump.WitnessRows

/-! # A polynomial check of the advertised jump count and permutation

No promise on the word, its entries or its length is used for this cost.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

variable {M : CostModel}

namespace WitnessRows

theorem pts_avoids {A : Type} [Code A] {l : A → List ℕ} (xs : PTS M l)
    (r : A → ℕ → ℕ → Bool) (test : PTS M fun q : A × ℕ × ℕ => r q.1 q.2.1 q.2.2) :
    PTS M fun a => avoids (r a) (l a) := by
  have outer : PTS M fun q : A × ℕ => (l q.1).getD q.2 0 :=
    PTS.getD' (pts_up xs) PTS.snd 0
  have inner : PTS M fun q : (A × ℕ) × ℕ => (l q.1.1).getD q.2 0 :=
    PTS.getD' (pts_up (pts_up xs)) PTS.snd 0
  have args : PTS M fun q : (A × ℕ) × ℕ =>
      (q.1.1,(l q.1.1).getD q.2 0,(l q.1.1).getD q.1.2 0) :=
    PTS.fst.fst'.pair (inner.pair (pts_up outer))
  exact pts_allB (PTS.range' (PTS.length' xs))
    (pts_allB (PTS.range' PTS.snd) (args.comp test).not')

theorem pts_coversAll {A : Type} [Code A] {n : A → ℕ} {l : A → List ℕ}
    (num : PTS M n) (xs : PTS M l) : PTS M fun a => coversAll (n a) (l a) :=
  pts_allB (PTS.range' num)
    (pts_anyB (pts_up xs) (PTS.eq' PTS.snd PTS.fst.snd'))

theorem pts_ordered : PTS M fun q : Poset × List ℕ => ordered q.1 q.2 := by
  have xs : PTS M fun q : Poset × List ℕ => q.2 := PTS.snd
  have p : PTS M fun q : Poset × List ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have nd := pts_avoids xs (fun _ x y => decide (x = y)) (PTS.eq' PTS.snd.fst' PTS.snd.snd')
  have ord := pts_avoids xs (fun q x y => entry (rowsOf q.1.code.lt) y x)
    (pts_entry (pts_up (p.comp pts_rowsOf)) PTS.snd.snd' PTS.snd.fst')
  exact (nd.and' (pts_coversAll (p.comp pts_N) xs)).and' ord

theorem pts_inspectList : PTS M fun x : Poset × ℕ × List ℕ => inspectList x.1 x.2 := by
  have n : PTS M fun x : Poset × ℕ × List ℕ => x.1.code.N :=
    (PTS.fst.comp pts_posetCode).comp pts_N
  have l : PTS M fun x : Poset × ℕ × List ℕ => x.2.2 := PTS.snd.snd'
  have data := PTS.fst.pair l
  have bounds := pts_allB l (PTS.lt' PTS.snd (pts_up n))
  exact bounds.and' ((data.comp pts_ordered).and'
    (PTS.eq' PTS.snd.fst' (data.comp pts_report).fst'))

end WitnessRows

theorem pts_witnessBit : PTS M fun x : Poset × ℕ × List ℕ => witnessBit x.1 x.2 :=
  WitnessRows.pts_inspectList.of_eq fun x => (WitnessRows.inspectList_eq x.1 x.2).symm

end HasseJump.Frontier.Transfer.Traversal
