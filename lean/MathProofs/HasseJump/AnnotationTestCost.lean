import MathProofs.HasseJump.AnnotationTestRoot

/-! # Uniform polynomial cost of the list tests

Each marking level contributes a fixed number of scans. The program
only needs the code of the records, with no equality test on colours.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {K : Type} [Code K] {M : CostModel}

namespace Tests

variable {p q : K → Bool}

theorem pts_implies (a : PTS M p) (b : PTS M q) :
    PTS M fun i => implies (p i) (q i) :=
  a.not'.or' b

theorem pts_hits (a : PTS M p) (b : PTS M q) :
    PTS M fun xs : List (K × K) => hits xs p q :=
  PTS.any' ((PTS.fst.comp a).and' (PTS.snd.comp b))

theorem pts_meets (a : PTS M p) (b : PTS M q) :
    PTS M fun s : BaseData K => meets s p q :=
  PTS.fst.comp (PTS.any' (a.and' b))

theorem pts_one : PTS M (one (K := K)) := by
  have z : PTS M fun x : K × Bool => x.2 := PTS.snd
  have used : PTS M fun s : BaseData (K × Bool) => s.1.any Prod.snd :=
    PTS.fst.comp (PTS.any' z)
  exact used.and' (PTS.snd.fst'.comp (pts_hits z z)).not'

theorem pts_atPoints {G : Type → Type} [Code (G ((K × Bool) × Bool))]
    {f : More G (K × Bool) → Bool} (h : PTS M f) :
    PTS M fun s : More (More G) K => atPoints (G := G) s f := by
  have key : PTS M fun t : More G (K × Bool) => one t.1 := PTS.fst.comp pts_one
  exact PTS.snd.comp (PTS.all' (pts_implies key h))

theorem pts_inside (a : PTS M p) :
    PTS M fun s : BaseData (K × Bool) => inside s p :=
  pts_meets (PTS.fst.comp a) PTS.snd

theorem pts_escapes (b : Bool) :
    PTS M fun s : BaseData (K × Bool) => escapes s b := by
  have s : PTS M fun t : BaseData (K × Bool) => t.2.2 := PTS.snd.snd'
  have z : PTS M fun x : K × Bool => x.2 := PTS.snd
  exact (s.fst'.comp (pts_hits z z.not')).or'
    ((PTS.const b).and' (s.snd'.comp (pts_hits z.not' z)))

theorem pts_reachesTest (b : Bool) (u : PTS M p) (v : PTS M q) :
    PTS M fun s : More BaseData K => reachesTest s b p q :=
  PTS.snd.comp (PTS.all' (pts_implies (pts_inside u)
    (pts_implies (pts_escapes b).not' (pts_inside v))))

theorem pts_prior (a : PTS M p) (b : PTS M q) :
    PTS M fun s : More BaseData K => prior s p q :=
  (PTS.fst.comp (pts_meets a b)).not'.and' (pts_reachesTest false a b)

theorem pts_project : PTS M (project (K := K)) :=
  PTS.fst.pair (PTS.snd.comp (PTS.map' PTS.fst))

theorem pts_degreeTest (a : PTS M p) (b : PTS M q) :
    PTS M fun s : More (More BaseData) K => degreeTest s p q := by
  have x : PTS M fun i : K × Bool => p i.1 := PTS.fst.comp a
  have y : PTS M fun i : K × Bool => q i.1 := PTS.fst.comp b
  have z : PTS M fun i : K × Bool => i.2 := PTS.snd
  have t : PTS M fun s : More BaseData (K × Bool) => s.1 := PTS.fst
  have sel := t.snd'.snd'.snd'
  have same := t.comp (pts_meets y z)
  have first := pts_implies (sel.comp (pts_hits x y))
    (pts_implies (sel.comp (pts_hits x z)) same)
  have second := pts_implies (sel.comp (pts_hits y x))
    (pts_implies (sel.comp (pts_hits z x)) same)
  exact pts_atPoints (G := BaseData) (K := K) (first.and' second)

theorem pts_coverTest (a : PTS M p) (b : PTS M q) :
    PTS M fun s : More (More BaseData) K => coverTest s p q := by
  have z : PTS M fun i : K × Bool => i.2 := PTS.snd
  have test := pts_implies (pts_prior (PTS.fst.comp a) z) (pts_prior z (PTS.fst.comp b)).not'
  exact (pts_project.comp (pts_prior a b)).and' (pts_atPoints (G := BaseData) (K := K) test)

theorem pts_pairTest (a : PTS M p) (b : PTS M q) :
    PTS M fun s : More (More BaseData) K => pairTest s p q := by
  have s : PTS M fun t : More (More BaseData) K => t.1.2.2 := PTS.fst.snd'.snd'
  have arc := s.fst'.comp (pts_hits a b)
  have sel := s.snd'.comp (pts_hits a b)
  have cov := pts_coverTest a b
  have back (d : Bool) : PTS M fun t : More (More BaseData) K =>
      reachesTest (project t) d q p := pts_project.comp (pts_reachesTest d b a)
  exact (pts_implies arc (back false).not').and'
    ((pts_implies sel cov).and' ((pts_degreeTest a b).and'
      (pts_implies cov (pts_implies sel.not' (back true).not'))))

-- Construct the product codes for the four nested marking levels.
set_option synthInstance.maxSize 1024

theorem pts_rootTest : PTS M (rootTest (K := K)) :=
  pts_atPoints (K := K) (G := More (More BaseData))
    (pts_atPoints (K := K × Bool) (G := More BaseData)
      (pts_pairTest (K := (K × Bool) × Bool) PTS.fst.snd' PTS.snd))

theorem pts_closedTest : PTS M (closedTest (K := K)) := by
  have used : PTS M fun s : StoreData (Ports K) => s.1.1 := PTS.fst.fst'
  have a : PTS M (slot (K := K) false) := PTS.snd.fst'
  have b : PTS M (slot (K := K) true) := PTS.snd.snd'
  exact (used.comp (PTS.any' a)).not'.and' (used.comp (PTS.any' b)).not'

end Tests

set_option synthInstance.maxSize 1024 in
theorem pts_finalTest : PTS M (finalTest (K := K)) :=
  Tests.pts_closedTest.and' Tests.pts_rootTest

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
