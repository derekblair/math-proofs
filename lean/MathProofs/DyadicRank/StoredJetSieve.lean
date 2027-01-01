import MathProofs.DyadicRank.Bicliques

/-! Collision elimination over a commutative ring. The continuation
contracts a whole list of independent middle roles at once. Only its
values on such lists matter, so it can use the stored path algorithm. -/
noncomputable section
namespace DyadicRank.StoredJet
open Finset
variable {V K : Type} [CommRing K] {p : ℕ}

def eliminate : (p : ℕ) → (Fin p → V → K) → (List (V → K) → K) → K
  | 0, _, F => F []
  | p+1, w, F =>
    eliminate p (fun i => w i.succ) (fun zs => F (w 0 :: zs)) -
      ∑ i : Fin p, eliminate p (mergeRole w i) F

variable [DecidableEq V]

def restrictRow (s : Finset V) (z : V → K) (a : V) : K :=
  if a ∈ s then z a else 0

theorem restrict_merge (s : Finset V) (w : Fin (p+1) → V → K) (i : Fin p) :
    (fun j => restrictRow s (mergeRole w i j)) =
      mergeRole (fun j => restrictRow s (w j)) i := by
  funext j a
  by_cases ha : a ∈ s <;> simp [restrictRow,mergeRole,ha]

variable [Fintype V]

def independent (s : Finset V) (zs : List (V → K)) :=
  (zs.map fun z => ∑ a, restrictRow s z a).prod

theorem eliminate_eq (S : V → V → Finset V) (w : Fin p → V → K)
    (c : V → V → K) (F : List (V → K) → K)
    (hF : ∀ zs, F zs = ∑ x, ∑ y, c x y * independent (S x y) zs) :
    eliminate p w F =
      ∑ x, ∑ y, c x y * injSum (fun i => restrictRow (S x y) (w i)) := by
  induction p generalizing c F with
  | zero =>
    simp [eliminate,hF,independent,injSum,Function.injective_of_subsingleton]
  | succ p ih =>
    have hhead : ∀ zs, F (w 0 :: zs) = ∑ x, ∑ y,
        (c x y * ∑ a, restrictRow (S x y) (w 0) a) * independent (S x y) zs := by
      intro zs
      rw [hF]
      simp only [independent,List.map_cons,List.prod_cons,mul_assoc]
    rw [eliminate,ih _ _ _ hhead]
    simp_rw [fun i => ih (mergeRole w i) c F hF,restrict_merge]
    rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset V)),
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset V)),
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [inj_step,mul_sub,← mul_sum (s := (univ : Finset (Fin p))),mul_assoc]

end DyadicRank.StoredJet
