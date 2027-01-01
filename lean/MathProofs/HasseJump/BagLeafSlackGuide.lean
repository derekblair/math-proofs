import MathProofs.HasseJump.BagLeafSlackCut
import MathProofs.HasseJump.BagLeafAdhesion

/-! # A simultaneous allowance at all guide positions

Fix one bag of the decomposition being projected. The private count
at a guide fork is the local contribution plus the two private child
counts. A child with many private names leaves too few names for the
other child to be large. The step therefore works for any incoming
charges below their allowances, including zero for an inactive side.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Guide Select

variable {n a K : ℕ} {G : Fin n → Fin n → Bool} {W P U : Area n}
  {d l r : GuideTree n}

theorem edge_guard (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P) :
    Guards G d.names (P ∩ d.bag) := by
  intro x hx y hy e
  by_cases up : x ∈ P
  · exact Or.inl (mem_inter.mpr ⟨up,lift (mem_inter.mpr ⟨up,hx⟩)⟩)
  obtain ⟨C,m,_,j⟩ := inside x (mem_sdiff.mpr ⟨hx,up⟩) y e
  exact (hy (GuideTree.subset_names_of_bag m j)).elim

theorem private_eq (W : Area n) (lift : P ∩ d.names ⊆ d.bag) :
    (W ∩ d.names) \ (P ∩ d.bag) = (W ∩ d.names) \ P := by
  ext x
  have up : x ∈ P → x ∈ d.names → x ∈ d.bag := fun h i => lift (mem_inter.mpr ⟨h,i⟩)
  simp only [mem_sdiff,mem_inter]
  tauto

theorem fork_amount (W P : Area n) (link : (GuideTree.fork U l r).Linked) :
    amount W (GuideTree.fork U l r).names (P ∩ U) =
      amount W U (P ∩ U) + amount W l.names (U ∩ l.bag) + amount W r.names (U ∩ r.bag) := by
  obtain ⟨_,_,upL,upR,both⟩ := link
  have cut : (W ∩ (U ∪ (l.names ∪ r.names))) \ (P ∩ U) =
      (((W ∩ U) \ (P ∩ U)) ∪ ((W ∩ l.names) \ U)) ∪ ((W ∩ r.names) \ U) := by
    ext x
    simp only [mem_sdiff,mem_inter,mem_union]
    tauto
  have left : Disjoint ((W ∩ U) \ (P ∩ U)) ((W ∩ l.names) \ U) :=
    disjoint_left.mpr fun _ h j => (mem_sdiff.mp j).2 (mem_inter.mp (mem_sdiff.mp h).1).2
  have right : Disjoint (((W ∩ U) \ (P ∩ U)) ∪ ((W ∩ l.names) \ U)) ((W ∩ r.names) \ U) := by
    refine disjoint_left.mpr fun x h j => (mem_sdiff.mp j).2 ?_
    rcases mem_union.mp h with m | m
    · exact (mem_inter.mp (mem_sdiff.mp m).1).2
    exact both (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp m).1).2,
      (mem_inter.mp (mem_sdiff.mp j).1).2⟩)
  unfold amount
  rw [GuideTree.names,private_eq W upL,private_eq W upR,cut,
    card_union_of_disjoint right,card_union_of_disjoint left]

def offer (a K : ℕ) (W : Area n) (d : GuideTree n) (P : Area n) :=
  bound a K W d.names (P ∩ d.bag)

def Composes (a K : ℕ) (W : Area n) : GuideTree n → Area n → Prop
  | .tip U, P =>
    Step a K (W ∩ (P ∩ U)).card (offer a K W (.tip U) P) (amount W U (P ∩ U))
  | .fork U l r, P =>
    (∀ i j, i ≤ offer a K W l U → j ≤ offer a K W r U →
      Step a K (W ∩ (P ∩ U)).card (offer a K W (.fork U l r) P)
        (amount W U (P ∩ U) + i + j)) ∧
      Composes a K W l U ∧ Composes a K W r U

theorem offer_mem (linked : OpenLinked G W) (fit : W.card ≤ K)
    (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P)
    (small : ∀ S ∈ adhesions d P, S.card ≤ a) :
    offer a K W d P ∈ loads a (K-(W ∩ (P ∩ d.bag)).card) :=
  bound_mem linked fit (edge_guard lift inside) (inter_subset_right.trans d.bag_subset_names)
    (small _ (incoming_mem d P))

theorem composes (linked : OpenLinked G W) (fit : W.card ≤ K)
    (link : d.Linked) (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P)
    (small : ∀ S ∈ adhesions d P, S.card ≤ a) : Composes a K W d P := by
  have m := offer_mem (d := d) (P := P) linked fit lift inside small
  revert m
  induction d generalizing P with
  | tip U =>
    intro m
    rw [Composes]
    rw [GuideTree.bag] at m
    apply step_of_le ((card_le_card inter_subset_left).trans fit) m
    exact le_reserve a (K-W.card) (amount W U (P ∩ U))
  | fork U l r il ir =>
    intro m
    rw [GuideTree.bag] at m
    obtain ⟨ll,lr,upL,upR,both⟩ := link
    have el : l.Inside G U := inside.child (r := r) rfl rfl lift both
    have er : r.Inside G U := inside.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    have sl : ∀ S ∈ adhesions l U, S.card ≤ a :=
      fun _ m => small _ (mem_insert_of_mem (mem_union_left _ m))
    have sr : ∀ S ∈ adhesions r U, S.card ≤ a :=
      fun _ m => small _ (mem_insert_of_mem (mem_union_right _ m))
    rw [Composes]
    refine ⟨?_,il ll upL el sl (offer_mem (d := l) linked fit upL el sl),
      ir lr upR er sr (offer_mem (d := r) linked fit upR er sr)⟩
    intro i j hi hj
    have sep : l.names ∩ r.names ⊆ U ∩ r.bag := by
      intro x hx
      exact mem_inter.mpr ⟨both hx,upR (mem_inter.mpr ⟨both hx,(mem_inter.mp hx).2⟩)⟩
    have one := other_small linked (edge_guard upL el) (inter_subset_right.trans l.bag_subset_names)
      (sl _ (incoming_mem l U)) sep
    refine step_of_le ((card_le_card inter_subset_left).trans fit) m ?_
    change _ ≤ reserve a (K-W.card) (amount W (GuideTree.fork U l r).names (P ∩ U))
    rw [fork_amount (U := U) (l := l) (r := r) W P ⟨ll,lr,upL,upR,both⟩]
    exact fork_le one hi hj

end HasseJump.Frontier.Detour.Leaf.Port.Slack
