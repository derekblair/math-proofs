import MathProofs.Erdos151.RamseySixReachCases
import MathProofs.Erdos151.RamseySixReachFive
import MathProofs.Erdos151.RamseySixReachJoined

/-! Split at the two actual degrees of the triples. Charge one for
each six in the lower bound on the ordered weight. Only a five
needs the ceiling on the number of edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

private theorem degree_cases (h : Rows A L) (a : (L x).card = 3) :
    (neighborsIn A univ x).card = 5 ∨
      (neighborsIn A univ x).card = 6 ∧ extraCost A L x = 1 := by
  have := h.degree x
  have := min_five h.thin x
  by_cases d : (neighborsIn A univ x).card = 5
  · exact .inl d
  have six : (neighborsIn A univ x).card = 6 := by omega
  exact .inr ⟨six,by simp [extraCost,surcharge,a,six]⟩

theorem Data.adjacent_impossible (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (hi : ∀ z, (L z).card = 3 → (neighborsIn A univ z).card = 5 → mass A univ ≤ 260)
    (out : Outside A D x y) (e : A.Adj x y)
    (need : bill A L + 4*(extraCost A L x + extraCost A L y) ≤
      4*((neighborsIn A D x).card+(neighborsIn A D y).card+2) + mass A D + 2) : False := by
  rcases degree_cases p.rows a with dx|⟨dx,i⟩ <;> rcases degree_cases p.rows b with dy|⟨dy,j⟩
  · obtain ⟨rx⟩ := p.reach out b e dx (hi x a dx)
    obtain ⟨ry⟩ := p.reach out.swap a e.symm dy (hi y b dy)
    exact p.reach_joined (j := 0) a b e dx dy (by decide) rx (fun _ => ry) (by omega)
  · obtain ⟨rx⟩ := p.reach out b e dx (hi x a dx)
    exact p.reach_joined (j := 1) a b e dx dy (by decide) rx (fun h => False.elim (by omega))
      (by omega)
  · obtain ⟨ry⟩ := p.reach out.swap a e.symm dy (hi y b dy)
    exact p.reach_joined (j := 1) b a e.symm dy dx (by decide) ry (fun h => False.elim (by omega))
      (by omega)
  exact p.reach_joined_six a b e (by omega)

theorem Data.separate_impossible (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (hi : ∀ z, (L z).card = 3 → (neighborsIn A univ z).card = 5 → mass A univ ≤ 260)
    (out : Outside A D x y) (ne : x ≠ y) (no : ¬ A.Adj x y)
    (need : bill A L + 4*(extraCost A L x + extraCost A L y) ≤
      4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D + 2) : False := by
  rcases degree_cases p.rows a with dx|⟨dx,i⟩ <;> rcases degree_cases p.rows b with dy|⟨dy,j⟩
  · exact p.reach_five a b ne no dx dy (hi x a dx) out (by omega)
  · exact p.reach_cases a b no dx dy (hi x a dx) out (by omega)
  · exact p.reach_cases b a (fun e => no e.symm) dy dx (hi y b dy) out.swap (by omega)
  exact p.reach_six a b ne (by omega)

end Erdos151.MarkSums.SixPairs
