import MathProofs.HasseJump.BagLeafPriceFlow
import MathProofs.HasseJump.BagLeafSlackRead

/-! # Simultaneous rounding at different prices

Compare the two private counts to assign slack, using a strict
majority. This comparison is independent of the price used by
the local rounding operation. The pointwise estimate holds for
every pair of incoming charges below their respective budgets.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price
open Finset Guide Select Slack

variable {n k K : ℕ} {G : Fin n → Fin n → Bool} {W P : Area n}
  {d : GuideTree n}

def budget (K : ℕ) (W : Area n) (d : GuideTree n) (P : Area n) :=
  majority K W d.names (P ∩ d.bag)

def rate (G : Fin n → Fin n → Bool) (W : Area n) (d : GuideTree n) (P : Area n) :=
  price G d.names (P ∩ d.bag) (W ∩ (P ∩ d.bag))

theorem budget_mem (linked : OpenLinked G W) (fit : W.card ≤ K) (d : GuideTree n) (P : Area n) :
    budget K W d P ∈ loads (rate G W d P) (K-(W ∩ (P ∩ d.bag)).card) := by
  have sub : P ∩ d.bag ⊆ d.names := inter_subset_right.trans d.bag_subset_names
  obtain ⟨ok,_,size,_⟩ := optimum G d.names (P ∩ d.bag) (W ∩ (P ∩ d.bag))
  obtain ⟨_,sep⟩ := ok.ordered inter_subset_right
  rw [rate,← size]
  exact majority_mem linked fit sub sep

/-- Every copy of a local alignment may choose its own two incoming
charges. Zero is permitted on an inactive side. -/
def Rounds (G : Fin n → Fin n → Bool) (K : ℕ) (W : Area n) : GuideTree n → Area n → Prop
  | .tip U, P =>
    Step (rate G W (.tip U) P) K (W ∩ (P ∩ U)).card (budget K W (.tip U) P)
      (amount W U (P ∩ U))
  | .fork U l r, P =>
    (∀ i j, i ≤ budget K W l U → j ≤ budget K W r U →
      Step (rate G W (.fork U l r) P) K (W ∩ (P ∩ U)).card (budget K W (.fork U l r) P)
        (amount W U (P ∩ U) + i + j)) ∧
      Rounds G K W l U ∧ Rounds G K W r U

theorem rounds (linked : OpenLinked G W) (fit : W.card ≤ K)
    (link : d.Linked) (P : Area n) : Rounds G K W d P := by
  induction d generalizing P with
  | tip U =>
    rw [Rounds]
    apply step_of_le ((card_le_card inter_subset_left).trans fit)
      (budget_mem linked fit (.tip U) P)
    exact le_reserve (W \ U).card (K-W.card) (amount W U (P ∩ U))
  | fork U l r il ir =>
    rw [Rounds]
    refine ⟨?_,il link.1 U,ir link.2.1 U⟩
    intro i j hi hj
    exact step_of_le ((card_le_card inter_subset_left).trans fit)
      (budget_mem linked fit (.fork U l r) P) (majority_fork (P := P) link hi hj)

def project (G : Fin n → Fin n → Bool) (K : ℕ) (W : Area n) : GuideTree n → Area n → ℕ
  | .tip U, P =>
    roundUp (rate G W (.tip U) P) (K-(W ∩ (P ∩ U)).card) (amount W U (P ∩ U))
  | .fork U l r, P =>
    roundUp (rate G W (.fork U l r) P) (K-(W ∩ (P ∩ U)).card)
      (amount W U (P ∩ U) + project G K W l U + project G K W r U)

theorem project_bounds (link : d.Linked) (ok : Rounds G K W d P) :
    amount W d.names (P ∩ d.bag) ≤ project G K W d P ∧
    project G K W d P ∈ loads (rate G W d P) (K-(W ∩ (P ∩ d.bag)).card) ∧
    project G K W d P ≤ budget K W d P ∧
    (W ∩ (P ∩ d.bag)).card + project G K W d P ≤ K := by
  induction d generalizing P with
  | tip U =>
    rw [Rounds] at ok
    exact ⟨ok.lower,ok.allowed,ok.upper,ok.total⟩
  | fork U l r il ir =>
    rw [Rounds] at ok
    obtain ⟨step,hl,hr⟩ := ok
    obtain ⟨loL,_,hiL,_⟩ := il link.1 hl
    obtain ⟨loR,_,hiR,_⟩ := ir link.2.1 hr
    have h := step _ _ hiL hiR
    refine ⟨?_,h.allowed,h.upper,h.total⟩
    rw [GuideTree.bag,fork_amount W P link]
    exact (Nat.add_le_add (Nat.add_le_add le_rfl loL) loR).trans h.lower

theorem root_rate (G : Fin n → Fin n → Bool) (W : Area n) (all : d.names = univ) :
    rate G W d ∅ = 0 := by
  have h : Blocks G univ (∅ : Area n) (∅ ∪ ∅) := by simp [Blocks]
  rw [rate,all,empty_inter,inter_empty]
  exact Nat.eq_zero_of_le_zero (price_le h)

/-- A single feasible decomposition works for all guide projections.
The arithmetic only requires linked name occurrences and full coverage
of the vertex set. The edge cover is needed later for reconstruction. -/
theorem simultaneous (sym : ∀ x y, G x y = G y x)
    (width : TreewidthLE (fun x y => G x y = true) k) :
    ∃ g, Fatness.Feasible G k g ∧ ∀ W ∈ g.bags, OpenLinked G W ∧
      ∀ d : GuideTree n, d.Linked → d.names = univ →
        Rounds G (k+1) W d ∅ ∧ W.card ≤ project G (k+1) W d ∅ ∧
          project G (k+1) W d ∅ ∈ loads 0 (k+1) := by
  obtain ⟨g,f,linked⟩ := Fatness.all_openLinked (k := k) sym
    (Fatness.from_treewidth (fun _ _ e => e) width)
  refine ⟨g,f,fun W m => ⟨linked W m,?_⟩⟩
  intro d link all
  have ok := rounds (linked W m) (f.2.2.2 W m) link ∅
  obtain ⟨lo,allowed,_,_⟩ := project_bounds link ok
  refine ⟨ok,?_,?_⟩
  · simpa only [amount,all,inter_univ,empty_inter,sdiff_empty] using lo
  rw [root_rate G W all] at allowed
  simpa only [empty_inter,inter_empty,card_empty,Nat.sub_zero] using allowed

end HasseJump.Frontier.Detour.Leaf.Port.Price
