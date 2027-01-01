import MathProofs.Erdos151.RamseySparse96

/-! Split the unmarked 130-edge test by the minimum score in a
68-edge cut. Both lists remain hypotheses. A low vertex is one
whose adjusted score is at most eighty. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace Window96
open Window94 MarkSums

def early : List (ℕ × ℕ) := [(4,44),(5,37),(6,30),(6,31),(7,25),(7,26)]
def late : List (ℕ × ℕ) := [(5,38),(5,39),(5,40),(6,32),(6,33),(6,34)]

theorem split_list : ∀ p ∈ Window95.outer12, p ∈ early ∨ p ∈ late := by decide

theorem late_score : ∀ p ∈ late, 10*p.1 + 76 ≤ 2*p.2 + 2*(p.1*p.1) := by decide

variable {A : SimpleGraph Point} {S : Finset Point}

def low (A : SimpleGraph Point) (S : Finset Point) (v : Point) :=
  score A S v ≤ 10*(neighborsIn A S v).card + 80

theorem many (h : Thin A S 7) (n : S.card = 25) (m : mass A S = 136)
    {b : ℕ} (floor : ∀ v ∈ S, 10*(neighborsIn A S v).card + b ≤ score A S v) :
    10 ≤ (82-b)*(S.filter (low A S)).card := by
  have line (v) (i : v ∈ S) :
      10*(neighborsIn A S v).card + 82 ≤ score A S v +
        (82-b)*(if low A S v then 1 else 0) := by
    have := floor v i
    split
    · rw [mul_one]
      omega
    next no =>
      unfold low score at no
      obtain ⟨_,even⟩ := mass_even A (dual A S v)
      unfold score
      omega
  have t := sum_le_sum line
  unfold score at t
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,n] at t
  rw [← rowsum_total] at t
  have eq := sum_congr (s₁ := S) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  change 10 ≤ (82-b)*(S.filter (fun v => low A S v)).card
  omega

def Copy68At (cuts : List (ℕ × ℕ)) : Prop :=
  ∀ {X : Point → Finset Point} (r : ResidualGraph 130 130 X) (x : Point),
    cut68 r.graph univ x → Minimum r.graph (dual r.graph univ x) 10 cuts → Contains34 X

theorem narrow {X : Point → Finset Point} (r : ResidualGraph 130 130 X)
    (out : ¬ Contains34 X) (test : Copy68At early) {x : Point}
    (cut : cut68 r.graph univ x) :
    let D := dual r.graph univ x
    Minimum r.graph D 10 late ∧
      (∀ w ∈ D, 10*(neighborsIn r.graph D w).card + 76 ≤ score r.graph D w) ∧
      2 ≤ (D.filter (low r.graph D)).card := by
  let D := dual r.graph univ x
  have n : D.card = 25 := by
    have size := dual_size (G := r.graph) (mem_univ x)
    rw [card_univ,Fintype.card_fin,cut.1] at size
    unfold D
    omega
  have h : Thin r.graph D 7 := r.thin34.away (mem_univ x)
  obtain ⟨v,i,c,k,e,best⟩ := Window95.at68_reduced h n cut.2
  have rest := (split_list _ k).resolve_left fun u => out (test r x cut ⟨v,i,c,u,e,best⟩)
  have first : 10*(neighborsIn r.graph D v).card + 76 ≤ score r.graph D v := by
    rw [score,e]
    exact late_score _ rest
  have floor (w) (j : w ∈ D) :
      10*(neighborsIn r.graph D w).card + 76 ≤ score r.graph D w := by
    have := best w j
    omega
  have t := many h n cut.2 floor
  refine ⟨⟨v,i,c,rest,e,best⟩,floor,?_⟩
  omega

theorem reduce (first : Copy68At early) (last : Copy68At late) : Sparse96 := by
  intro X r out L _ _ _ _ _ _ _ _ _ _ _ cuts
  have count := cuts.1
  obtain ⟨x,i⟩ := card_pos.mp
    (show 0 < (univ.filter (cut68 r.graph univ)).card by omega)
  have cut := (mem_filter.mp i).2
  exact (out (last r x cut (narrow r out first cut).1)).elim

end Window96
open MarkSums

theorem bound_from_windows96 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67)
    (early : Window96.Copy68At Window96.early) (late : Window96.Copy68At Window96.late)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_sparse96 G hk n h short copy (Window96.reduce early late) first second

end Erdos151
