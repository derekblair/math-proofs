import MathProofs.HasseJump.Indexed

/-! # Ordered regions and interfaces produced at a numerical fork -/
namespace HasseJump.Frontier.Transport
open HasseTreedepth Param
variable {α : Type} [Code α] {M : CostModel}

private def testable (M : CostModel) (S : α → Finset ℕ) :=
  PTS M fun q : α × ℕ => decide (q.2 ∈ S q.1)

variable {A C : α → Finset ℕ}

private theorem union_test (a : testable M A) (c : testable M C) :
    testable M fun i => A i ∪ C i := by
  unfold testable at *
  exact (a.or' c).of_eq fun q => by simp

private theorem inter_test (a : testable M A) (c : testable M C) :
    testable M fun i => A i ∩ C i := by
  unfold testable at *
  exact (a.and' c).of_eq fun q => by simp

private theorem diff_test (a : testable M A) (c : testable M C) :
    testable M fun i => A i \ C i := by
  unfold testable at *
  exact (a.and' c.not').of_eq fun q => by simp

private theorem list_test {D : α → List ℕ} (d : PTS M D) :
    testable M fun i => (D i).toFinset := pts_inList (pts_up d) PTS.snd

private theorem restore {L : α → List ℕ} (l : PTS M L) (a : testable M A) :
    PTS M fun i => listing (L i) (A i) := PTS.filter₂ l a

def regions (xs : List ℕ) (k : ℕ) (D B : Finset ℕ) (q : Pattern ℕ) :=
  let T := D ∩ q.1.toFinset
  let X := marks xs k D B ∪ T
  let L := q.2.toFinset ∪ T
  let R := ((D \ q.1.toFinset) \ q.2.toFinset) ∪ T
  (listing xs X, listing xs L, listing xs (L ∩ X), listing xs R, listing xs (R ∩ X))

theorem pts_regions {J : α → ℕ} {L D B : α → List ℕ} {G : α → List (List Bool)} {K N : α → ℕ}
    (l : PTS M L) (g : PTS M G) (k : PTS M K) (d : PTS M D) (b : PTS M B)
    (nd : ∀ a, (B a).Nodup)
    (bound : ∀ a, (markList (L a) (K a) (D a) (B a)).length ≤ J a)
    (n : PTS M N) (pad : ∀ a, 3^(J a) ≤ N a) :
    PTS M fun i => regions (L i) (K i) (D i).toFinset (B i).toFinset
      (forkSplit (L i) (G i) (K i) (D i) (B i)) := by
  have q := pts_forkSplit l g k d b bound n pad
  have fresh := pts_prefix (pts_difference l d b)
    ((((PTS.const 4).mul k).add (PTS.const 1)).sub (PTS.length' b))
  have w : testable M fun i => marks (L i) (K i) (D i).toFinset (B i).toFinset := by
    unfold marks
    simp only [List.toFinset_card_of_nodup (nd _)]
    exact union_test (list_test b) (list_test fresh)
  have t := inter_test (list_test d) (list_test q.fst')
  have x := union_test w t
  have left := union_test (list_test q.snd') t
  have right := union_test (diff_test (diff_test (list_test d) (list_test q.fst'))
    (list_test q.snd')) t
  exact (restore l x).pair ((restore l left).pair ((restore l (inter_test left x)).pair
    ((restore l right).pair (restore l (inter_test right x)))))

end HasseJump.Frontier.Transport
