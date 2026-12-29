import MathProofs.HasseJump.ExpressionProbeScalar

/-! # A polynomial yes-or-no test is enough

Test every budget below the vertex count. The number of rejections
is the exact minimum rank, including zero on an empty order. The
threshold predicate quantifies directly over sides. It mentions no
particular minimizer, representative family or search program.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset Exterior
open Cuts.Numeric (code)
open Profiles (target)

abbrev Test := (Poset × List ℕ × List ℕ) × ℕ → Bool

def Decides (d : Test) :=
  ∀ (p : Poset) (T W : Finset (Fin p.code.N)), W ⊆ T → ∀ j,
    d ((p,code T,code W),j) = true ↔
      ∃ A, T ∩ A = W ∧ cutRank (target false p) A ≤ j

def rejections (d : Test) : Value := fun q =>
  ((List.range q.1.code.N).filter fun j => !d (q,j)).length

def atMost (f : Value) : Test := fun q => decide (f q.1 ≤ q.2)

variable {d : Test} {f : Value} {M : CostModel}

theorem feasible (p : Poset) (T W : Finset (Fin p.code.N)) (sub : W ⊆ T) (j : ℕ) :
    (∃ A, T ∩ A = W ∧ cutRank (target false p) A ≤ j) ↔
    cutRank (target false p) (solve (target false p) T W) ≤ j := by
  have h := solve_spec (G := target false p) sub
  constructor
  · rintro ⟨A,e,le⟩
    exact (h.minimum A e).trans le
  · exact fun le => ⟨_,h.1,le⟩

theorem atMost_spec (h : Values f) : Decides (atMost f) := by
  intro p T W sub j
  simp only [atMost,decide_eq_true_eq,h p T W sub,feasible p T W sub j]

theorem rejections_spec (h : Decides d) : Values (rejections d) := by
  intro p T W sub
  let A := solve (target false p) T W
  let r := cutRank (target false p) A
  have upper : Cuts.load (target false p) A ≤ A.card := card_image_le
  have cap : r ≤ p.code.N :=
    (rank_le_load (target false p) A).trans (upper.trans
      ((card_le_univ A).trans_eq (Fintype.card_fin _)))
  let q := (p,code T,code W)
  let xs := (List.range p.code.N).filter fun j => !d (q,j)
  have eq : xs.toFinset = range r := by
    ext j
    have good : d (q,j) = true ↔ r ≤ j := (h p T W sub j).trans (feasible p T W sub j)
    simp only [xs,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.not_eq_true',mem_range]
    rw [Bool.eq_false_iff,ne_eq,good]
    omega
  have clean : xs.Nodup := List.nodup_range.filter _
  change xs.length = r
  rw [← List.toFinset_card_of_nodup clean,eq,card_range]

theorem pts_rejections (time : PT M d) : PTS M (rejections d) := by
  let Q := Poset × List ℕ × List ℕ
  have names : PTS M fun q : Q => List.range q.1.code.N :=
    PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)
  exact PTS.length' (PTS.filter₂ (P := fun (q : Q) j => !d (q,j)) names
    (PTS.of_bool time.not))

theorem decision_iff :
    (∃ d, Decides d ∧ PT M d) ↔ ∃ f, Values f ∧ PTS M f := by
  constructor
  · rintro ⟨_,ok,time⟩
    exact ⟨_,rejections_spec ok,pts_rejections time⟩
  · rintro ⟨_,ok,cost⟩
    exact ⟨_,atMost_spec ok,(PTS.fst.comp cost).le PTS.snd⟩

theorem decision (ok : Decides d) (time : PT M d) :
    (∀ b, Tapes M b (fun _ => True) (budget b)) ∧ Reports M (fun _ => True) :=
  scalar (rejections_spec ok) (pts_rejections time)

end HasseJump.Clique.Search.Probe.Numeric
