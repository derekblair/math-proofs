import MathProofs.HasseJump.BagProfileExtract
import MathProofs.HasseJump.BagProfileReviewCost

/-! # From unordered numerical bags to the checked report

The list may contain repeated rows. No edge of the realizing tree,
bag order or proof of how the bags were found is used at run time.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Direct
open HasseTreedepth Param Transfer.Traversal

abbrev Family := List (List ℕ)

def pairs (bags : Family) : Saved := bags.flatMap fun row => row ×ˢ row

def tape (P : Poset) (bags : Family) := Writer.writeTape P (pairs bags)

def fromBags (P : Poset) (k : ℕ) (bags : Family) : Solution := report P k (pairs bags)

variable {P : Poset} {k : ℕ} {M : CostModel}

/-- It suffices to realize pair incidences on valid names. -/
def Realizes (T : Decomposition (HasseAdj P.code.rel) k) (bags : Family) : Prop :=
  ∀ x y : Fin P.code.N, (∃ b ∈ bags, x.val ∈ b ∧ y.val ∈ b) ↔ Profile.together T x y

theorem pair_mem (bags : Family) (x y : ℕ) :
    (pairs bags).any (matchesPair x y) = true ↔ ∃ b ∈ bags, x ∈ b ∧ y ∈ b := by
  rw [pairs,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,j⟩,mem,yes⟩
    obtain ⟨row,hr,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨a,b⟩ := List.mem_product.mp m
    simp only [matchesPair,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    rcases yes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨row,hr,a,b⟩
    · exact ⟨row,hr,b,a⟩
  rintro ⟨row,hr,a,b⟩
  exact ⟨(x,y),List.mem_flatMap.mpr ⟨row,hr,List.mem_product.mpr ⟨a,b⟩⟩,
    by simp [matchesPair]⟩

variable {T : Decomposition (HasseAdj P.code.rel) k} {bags : Family}

theorem pairs_eq (h : Realizes T bags) : current P (pairs bags) = Profile.together T := by
  funext x y
  apply propext
  simp only [current,relation,edge,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,
    Pairs.edge_iff,pair_mem,h x y]
  refine ⟨?_,Or.inr⟩
  rintro ((rfl | e) | together)
  · exact ⟨T.home x,T.occurs x,T.occurs x⟩
  · exact T.edge _ _ e
  · exact together

theorem fromBags_spec (h : Realizes T bags) :
    (tape P bags).length = 2*P.code.N+1 ∧
    ∃ t : BagTree (Fin P.code.N), tape P bags = BagTree.write Fin.val t ∧
      BagTree.Valid (HasseAdj P.code.rel) t k :=
  write_spec T (pairs_eq h)

theorem fromBags_checked {d : Question → Bool} (h : Realizes T bags)
    (best : k = treewidth (HasseAdj P.code.rel)) (ok : Correct d) :
    Review.check d (P,fromBags P k bags) = ((true,true),true) ∧
      (fromBags P k bags).2.2.2.length = 2*P.code.N+1 :=
  report_checked T (pairs_eq h) best ok

theorem pts_pairs : PTS M pairs :=
  PTS.flatMap₂ (F := fun (_ : Family) (row : List ℕ) => row ×ˢ row) PTS.ident (PTS.product' PTS.snd PTS.snd)

theorem pts_tape : PTS M fun q : Poset × Family => tape q.1 q.2 :=
  (PTS.fst.pair (PTS.snd.comp pts_pairs)).comp Writer.pts_writeTape

end HasseJump.Frontier.Exact.Incidence.Coded.Direct
