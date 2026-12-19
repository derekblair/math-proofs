import MathProofs.Erdos151.RamseyInventory

/-! Count deletions attaining a specified edge bound. Credit two
units exactly at the desired order and mass. At that order, parity
supplies those units whenever the minimum is not attained. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

/-- Each triple gives a minimum number of choices of root, followed by
the order and edge count after deleting its closed neighborhood. -/
def Descent (G : SimpleGraph V) (S : Finset V) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (r,q,e) :: rest => ∃ B ⊆ S, r ≤ B.card ∧ ∀ v ∈ B,
      (dual G S v).card = q ∧ mass G (dual G S v) = 2 * e ∧ Descent G (dual G S v) rest

def deletionLine (k n q e a b : ℕ) : Bool :=
  ((List.range (k + 2)).all fun d =>
    let i := n - (d + 1)
    decide (cutoff k ≤ i ∨
      a * d + b ≤ 2 * edgeFloor k i + 2 * (d * d) +
        if i = q ∧ edgeFloor k i = e then 2 else 0))

theorem Thin.descent {k n m r q e : ℕ} {rest : List (ℕ × ℕ × ℕ)}
    (h : Thin G S (k + 1)) (nS : S.card = n) (mS : mass G S = 2 * m)
    (a b : ℕ) (hi : k ≤ 9) (score : (n - a) * (2 * m) + 2 * r ≤ n * b)
    (line : deletionLine k n q e a b = true)
    (nextStep : ∀ T, Thin G T k → T.card = q → mass G T = 2 * e → Descent G T rest) :
    Descent G S ((r,q,e) :: rest) := by
  let good := fun v => (dual G S v).card = q ∧ mass G (dual G S v) = 2 * e
  let B := S.filter good
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · simp only [deletionLine,List.all_eq_true,List.mem_range,decide_eq_true_eq] at line
    have each (v) (u : v ∈ S) : a * (neighborsIn G S v).card + b ≤
        mass G (dual G S v) + 2 * ((neighborsIn G S v).card * (neighborsIn G S v).card) +
          if good v then 2 else 0 := by
      have l := line (neighborsIn G S v).card (by have := h.deg u; omega)
      rw [show n - ((neighborsIn G S v).card + 1) = (dual G S v).card from
        by have := dual_size (G := G) u; omega] at l
      obtain ⟨sz,lb⟩ := edge_bounds k hi (h.away u)
      obtain ⟨_,ev⟩ := mass_even G (dual G S v)
      unfold good
      split_ifs at l ⊢ <;> omega
    have p := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      ← mul_sum,← mul_sum,← rowsum_total,← sum_filter,sum_const,smul_eq_mul] at p
    have eq := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at eq
    rw [← nS,← mS,Nat.sub_mul] at score
    change r ≤ (S.filter fun v => good v).card
    unfold mass at *
    dsimp only [good] at *
    omega
  · intro v u
    obtain ⟨p,x,y⟩ := mem_filter.mp u
    exact ⟨x,y,nextStep _ (h.away p) x y⟩

theorem Thin.descent15 (h : Thin G S 5) (n : S.card = 15) (m : mass G S = 2 * 25) :
    Descent G S [(5,11,15)] :=
  h.descent n m 2 44 (by decide) (by decide) (by decide +kernel)
    (fun _ _ _ _ => trivial)

theorem Thin.descent20 (h : Thin G S 6) (n : S.card = 20) (m : mass G S = 2 * 42) :
    Descent G S [(12,15,25),(5,11,15)] :=
  h.descent n m 6 60 (by decide) (by decide) (by decide +kernel)
    (fun _ t => t.descent15)

theorem Thin.descent26 (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 2 * 69) :
    Descent G S [(6,20,42),(12,15,25),(5,11,15)] :=
  h.descent n m 8 96 (by decide) (by decide) (by decide +kernel)
    (fun _ t => t.descent20)

theorem Thin.descent34 (h : Thin G S 8) (n : S.card = 34) (m : mass G S = 2 * 118) :
    Descent G S [(22,26,69),(6,20,42),(12,15,25),(5,11,15)] :=
  h.descent n m 12 154 (by decide) (by decide) (by decide +kernel)
    (fun _ t => t.descent26)

end Erdos151
