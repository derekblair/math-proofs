import MathProofs.HasseJump.BagLeafSlackGuide

/-! # Allocating unused capacity to the larger open side

An auxiliary cut can delete private names as well as adhesion names.
A tie between the two private counts spends no slack. The bound used
for rounding can now vary with the edge and the mask.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Guide Select

variable {n K : ℕ} {G : Fin n → Fin n → Bool} {W D S P U F X : Area n}
  {l r : GuideTree n}

def majority (K : ℕ) (W D S : Area n) := bound (W \ D).card K W D S

/-- After deleting the mask and X, separate the two open sides. -/
def Separates (G : Fin n → Fin n → Bool) (D S C F X : Area n) :=
  Guards G F (C ∪ X) ∧ D \ S ⊆ F ∪ X ∧ F ⊆ D ∪ X

theorem smaller_le (linked : OpenLinked G W) (sub : S ⊆ D)
    (sep : Separates G D S (W ∩ S) F X) :
    amount W D S ≤ X.card ∨ (W \ D).card ≤ X.card := by
  obtain ⟨cut,lo,hi⟩ := sep
  have sides := linked F _ cut
  have eq : ((W ∩ S) ∪ X) \ W = X \ W := by
    ext z
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  rw [eq] at sides
  have charge (Y Z : Area n) (incl : Y ⊆ Z ∪ (X ∩ W))
      (le : Z.card ≤ (X \ W).card) : Y.card ≤ X.card :=
    (card_le_card incl).trans ((card_union_le _ _).trans
      ((Nat.add_le_add_right le _).trans_eq (card_sdiff_add_card_inter X W)))
  rcases sides with h | h
  · left
    refine charge _ _ ?_ h
    intro z hz
    obtain ⟨m,off⟩ := mem_sdiff.mp hz
    obtain ⟨w,d⟩ := mem_inter.mp m
    by_cases x : z ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨x,w⟩)
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨w,(mem_union.mp (lo (mem_sdiff.mpr ⟨d,off⟩))).resolve_right x⟩,
        fun b => off (mem_inter.mp ((mem_union.mp b).resolve_right x)).2⟩)
  right
  refine charge _ _ ?_ h
  intro z hz
  obtain ⟨w,off⟩ := mem_sdiff.mp hz
  by_cases x : z ∈ X
  · exact mem_union_right _ (mem_inter.mpr ⟨x,w⟩)
  exact mem_union_left _ (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨w,fun f => off ((mem_union.mp (hi f)).resolve_right x)⟩,
      fun b => off (sub (mem_inter.mp ((mem_union.mp b).resolve_right x)).2)⟩)

theorem majority_mem (linked : OpenLinked G W) (fit : W.card ≤ K)
    (sub : S ⊆ D) (sep : Separates G D S (W ∩ S) F X) :
    majority K W D S ∈ loads X.card (K-(W ∩ S).card) := by
  have sides := smaller_le linked sub sep
  rw [mem_loads,split_capacity fit sub]
  unfold majority bound reserve
  split <;> omega

theorem majority_sum {x y u p q i j h σ : ℕ}
    (left : x ≤ reserve i σ p) (right : y ≤ reserve j σ q)
    (apartL : p ≤ j) (apartR : q ≤ i) (downL : h ≤ i) (downR : h ≤ j) :
    u+x+y ≤ reserve h σ (u+p+q) := by
  unfold reserve at left right ⊢
  split_ifs at left right ⊢ <;> omega

theorem majority_fork {x y : ℕ} (link : (GuideTree.fork U l r).Linked)
    (left : x ≤ majority K W l.names (U ∩ l.bag))
    (right : y ≤ majority K W r.names (U ∩ r.bag)) :
    amount W U (P ∩ U) + x + y ≤
      majority K W (GuideTree.fork U l r).names (P ∩ U) := by
  have upL := link.2.2.1
  have upR := link.2.2.2.1
  have both := link.2.2.2.2
  have sepL : r.names ∩ l.names ⊆ U ∩ l.bag := by
    intro z hz
    have inU := both (mem_inter.mpr (mem_inter.mp hz).symm)
    exact mem_inter.mpr ⟨inU,upL (mem_inter.mpr ⟨inU,(mem_inter.mp hz).2⟩)⟩
  have sepR : l.names ∩ r.names ⊆ U ∩ r.bag := fun _ m =>
    mem_inter.mpr ⟨both m,upR (mem_inter.mpr ⟨both m,(mem_inter.mp m).2⟩)⟩
  have sl : l.names ⊆ (GuideTree.fork U l r).names :=
    subset_union_left.trans subset_union_right
  have sr : r.names ⊆ (GuideTree.fork U l r).names :=
    subset_union_right.trans subset_union_right
  unfold majority bound at left right ⊢
  rw [fork_amount W P link]
  exact majority_sum left right (other_le W sepL) (other_le W sepR)
    (card_le_card (sdiff_subset_sdiff (subset_refl W) sl))
    (card_le_card (sdiff_subset_sdiff (subset_refl W) sr))

theorem majority_step {x y : ℕ} (linked : OpenLinked G W) (fit : W.card ≤ K)
    (link : (GuideTree.fork U l r).Linked)
    (sep : Separates G (GuideTree.fork U l r).names (P ∩ U) (W ∩ (P ∩ U)) F X)
    (left : x ≤ majority K W l.names (U ∩ l.bag))
    (right : y ≤ majority K W r.names (U ∩ r.bag)) :
    Step X.card K (W ∩ (P ∩ U)).card
      (majority K W (GuideTree.fork U l r).names (P ∩ U))
      (amount W U (P ∩ U) + x + y) :=
  step_of_le ((card_le_card inter_subset_left).trans fit)
    (majority_mem linked fit (inter_subset_right.trans (GuideTree.fork U l r).bag_subset_names) sep)
    (majority_fork link left right)

end HasseJump.Frontier.Detour.Leaf.Port.Slack
