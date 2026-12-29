import MathProofs.HasseJump.PairProjectionOrder

/-! # Testing the private-pair promise with one strict closure -/

namespace HasseJump.PairProjection
open HasseTreedepth Param

def checkRow (q : PosetCode × PosetCode) (i : ℕ) :=
  entry (rowsOf q.1.lt) (2*i) (2*i+1) && !entry (rowsOf q.2.lt) i i

def test (p : PosetCode) :=
  decide (2 * (p.N/2) = p.N) && (List.range (p.N/2)).all (checkRow (p,code p))

theorem pts_test {M : CostModel} : PTS M test := by
  have size : PTS M fun p : PosetCode => p.N / 2 := pts_N.div (PTS.const 2)
  have i : PTS M fun q : PosetCode × ℕ => q.2 := PTS.snd
  have m := (PTS.const 2).mul i
  have row : PTS M fun q : PosetCode × ℕ => checkRow (q.1,code q.1) q.2 :=
    (pts_entry (PTS.fst.comp pts_rowsOf) m (m.add (PTS.const 1))).and'
      (pts_entry ((PTS.fst.comp pts_code).comp pts_rowsOf) i i).not'
  exact (PTS.eq' ((PTS.const 2).mul size) pts_N).and' (pts_allB size.range' row)

theorem test_iff {P : Poset} (h : P.code.height ≤ 2) :
    test P.code = true ↔ KnownPairs P.code := by
  let p := P.code
  have row (hn : EvenSize p) (i : Half p) :
      checkRow (p,code p) i.val = true ↔
        p.rel (label hn (i,false)) (label hn (i,true)) ∧ ¬ (code p).rel i i := by
    have a : 2*i.val < p.N := (label hn (i,false)).isLt
    have b : 2*i.val+1 < p.N := (label hn (i,true)).isLt
    have c : i.val < (code p).N := i.isLt
    simp only [checkRow,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      entry_rowsOf p a b,entry_rowsOf (code p) c c]
    rfl
  rw [recognize h,test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hn,all⟩
    have good (i : Half p) := (row hn i).mp (all _ (List.mem_range.mpr i.isLt))
    refine ⟨hn,fun i => (good i).1,?_⟩
    change IsStrictOrder _ (code p).rel
    exact { irrefl := fun i => (good i).2
            trans := fun i j k a b =>
              (reach p i k).mpr (((reach p i j).mp a).trans ((reach p j k).mp b)) }
  · rintro ⟨hn,pr,strict⟩
    refine ⟨hn,fun i hi => ?_⟩
    let x : Half p := ⟨i,List.mem_range.mp hi⟩
    exact (row hn x).mpr ⟨pr x,strict.irrefl x⟩

end HasseJump.PairProjection
