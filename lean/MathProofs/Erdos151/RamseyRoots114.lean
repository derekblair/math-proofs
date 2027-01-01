import MathProofs.Erdos151.RamseySpecial114
import MathProofs.Erdos151.RamseyFew107

/-! At 131 the unrestricted deficit count needs only the two floors on
sevens and eights. This gives a common 25/69 test with the 132 endpoint. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Roots114
open Envelope113 Catalog113 Parity103 Parity104

def roots (A : SimpleGraph P) :=
  univ.filter fun x => deg A x = 8 ∧ mass A (dual A univ x) = 138

def extra (q : ℕ) := q*(q+1) - 3

theorem twelve {A : SimpleGraph P} (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : ∀ x, deg A x = 7 → 152 ≤ mass A (dual A univ x))
    (eight : ∀ x, deg A x = 8 → 138 ≤ mass A (dual A univ x)) :
    12 + (∑ x, extra (loss A x)) ≤ (roots A).card := by
  have budget : (∑ x, load A x) = ∑ x, deg A x * loss A x := count A _
  have fee : ∀ d ≤ 8, d*(8-d) + (8-d)*((8-d)+1) = 9*(8-d) := by decide
  have fees (x) (i : x ∈ univ) :
      deg A x * loss A x + loss A x * (loss A x + 1) = 9*loss A x := fee _ (h.deg i)
  have total := sum_congr (s₁ := univ) rfl fees
  rw [sum_add_distrib,← budget,← mul_sum,Few107.bank h m] at total
  have line (x) (_ : x ∈ univ) :
      3 + extra (loss A x) ≤ load A x + loss A x*(loss A x+1) +
        (if deg A x = 8 ∧ mass A (dual A univ x) = 138 then 1 else 0) := by
    have := Parity104.split h x
    have lo := seven x
    have hi := eight x
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have eq : loss A x = 8 - deg A x := rfl
    unfold extra
    by_cases high : deg A x = 8
    · rw [show loss A x = 0 by omega]
      split <;> omega
    by_cases mid : deg A x = 7
    · rw [show loss A x = 1 by omega]
      omega
    have prod := Nat.mul_le_mul (show 2 ≤ loss A x by omega)
      (show 3 ≤ loss A x+1 by omega)
    omega
  have all := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    sum_add_distrib,sum_add_distrib,← card_filter] at all
  rw [total] at all
  change 34 * 3 + _ ≤ 9 * 10 + (roots A).card at all
  omega

/-- The root, its neighbors and the induced graph on the cut stay fixed.
The rows may grow. The numbering concerns the maximal graph only. -/
def Reached (tables : List (List ℕ)) (G : SimpleGraph P) (x : P) : Prop :=
  let T := dual G univ x
  ∃ H : SimpleGraph P, G ≤ H ∧
    Maximal (Frame x (neighborsIn G univ x) T (neighborsIn G T)) H ∧
      ∃ g ∈ tables, Numbered H g

def absent (tables : List (List ℕ)) (G : SimpleGraph P) :=
  (roots G).filter fun x => ¬Reached tables G x

variable {tables : List (List ℕ)} {lo hi : ℕ} {X : P → Finset P}

private theorem has_root {G : SimpleGraph P}
    (lt : (absent tables G).card < (roots G).card) : ∃ x, Reached tables G x := by
  by_contra fail
  apply (not_le_of_gt lt)
  apply card_le_card
  intro x i
  exact mem_filter.mpr ⟨i,fun h => fail ⟨x,h⟩⟩

private theorem inside {H : SimpleGraph P} {g : List ℕ}
    (ok : tables.all within = true) (i : g ∈ tables) (num : Numbered H g) :
    ∃ p : P ≃ P, ∀ a b, H.Adj (p a) (p b) → joins a b = true := by
  obtain ⟨p,e⟩ := num
  have check : within g = true := List.all_eq_true.mp ok g i
  unfold within at check
  have incl : ∀ a : P, g.getD a.val 0 &&& graph.getD a.val 0 = g.getD a.val 0 :=
    of_decide_eq_true check
  refine ⟨p,fun a b edge => ?_⟩
  have hit : (g.getD a.val 0 &&& graph.getD a.val 0).testBit b.val = true := by
    rw [incl]
    exact (e a b).mp edge
  rw [Nat.testBit_and] at hit
  exact (Bool.and_eq_true_iff.mp hit).2

theorem copy_of_fewer (r : ResidualGraph lo hi X) (ok : tables.all within = true)
    (lt : (absent tables r.graph).card < (roots r.graph).card) : Contains34 X := by
  obtain ⟨v,h⟩ := has_root lt
  obtain ⟨H,sub,_,g,i,num⟩ := h
  obtain ⟨p,yes⟩ := inside ok i num
  exact copy r ⟨p,fun a b edge => yes a b (sub edge)⟩

end Erdos151.Roots114
