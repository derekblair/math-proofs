import MathProofs.Erdos151.RamseyWindow111
import MathProofs.Erdos151.RamseyPriority112

/-! Keep all strict minima. At equality choose a seven first. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104 Window94

def strictEarly : List (ℕ × ℕ) :=
  [(7,30),(7,31),(7,32),(6,37),(6,38),(5,44),(5,45)]

def strictLate : List (ℕ × ℕ) := [(6,39),(6,40),(5,46)]

private theorem strict_cases {d c : ℕ} (bound : d ≤ 7)
    (row : 154 ≤ 2*c + 2*(d*7)) (low : 2*c + 2*(d*d) < 94 + 10*d)
    (a : d = 7 → 30 ≤ c) (b : d = 6 → 37 ≤ c)
    (e : d = 5 → 44 ≤ c) (f : d = 4 → 51 ≤ c) :
    (d,c) ∈ strictEarly ++ strictLate := by
  interval_cases d <;> simp [strictEarly,strictLate] at * <;> omega

variable {A : SimpleGraph V} {S : Finset V}

theorem select (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (h : Thin A S 7) (n : S.card = 26) (m : mass A S = 154) :
    Minimum A S 10 (strictEarly ++ strictLate) ∨ Minimum A S 10 [(7,33)] ∨
      (4 ≤ (ties A S 6).card ∧ Minimum A S 10 [(6,41)]) := by
  let rank := fun v => score A S v + (70 - 10*(neighborsIn A S v).card)
  obtain ⟨x,i,least⟩ := exists_min_image S rank (card_pos.mp (by omega))
  have best (y) (j : y ∈ S) : score A S x + 10*(neighborsIn A S y).card ≤
      score A S y + 10*(neighborsIn A S x).card := by
    have le := least y j
    unfold rank at le
    have := h.deg i
    have := h.deg j
    omega
  by_cases low : score A S x < 94 + 10*(neighborsIn A S x).card
  · obtain ⟨c,eq⟩ := mass_even A (dual A S x)
    refine .inl ⟨x,i,c,?_,eq,best⟩
    have size := dual_size (G := A) i
    have small := h.away i
    have := h.mass_split i
    have := h.rowsum_le x
    rw [score,eq] at low
    apply strict_cases (h.deg i) (by omega) low
    · intro d
      have cut := (edge_bounds 6 (by decide) small).2
      rw [show (dual A S x).card = 18 by omega,eq] at cut
      change 2 * 30 ≤ 2 * c at cut
      omega
    · intro d
      have := floors.1 small (by omega)
      omega
    · intro d
      have := floors.2.1 small (by omega)
      omega
    intro d
    have := floors.2.2 small (by omega)
    omega
  refine .inr (high_minimum h n m ?_)
  intro y j
  have := best y j
  omega

def FourSixes : Prop :=
  ∀ {A : SimpleGraph V} {S N D L : Finset V}, Extension A S N D L →
    4 ≤ (ties A S 6).card → ¬ Minimum A S 10 [(6,41)]

theorem impossible112 (h : Thin A univ 8) (m : mass A univ = 262)
    (d : ∀ x, 7 ≤ deg A x) (need : ∀ x, 2 ≤ load A x)
    (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (first : Exclude strictEarly) (last : Exclude strictLate)
    (seven : Exclude [(7,33)]) (six : FourSixes) : False := by
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (quiet A).card by have := many h m d need; omega)
  have extn := extend h m d need i
  dsimp only at extn
  rcases select floors extn.core extn.size extn.edges with ⟨y,j,c,b,eq,least⟩|z|⟨p,q⟩
  · rcases List.mem_append.mp b with a|a
    · exact first extn ⟨y,j,c,a,eq,least⟩
    exact last extn ⟨y,j,c,a,eq,least⟩
  · exact seven extn z
  exact six extn p q

end Erdos151.Quiet111
