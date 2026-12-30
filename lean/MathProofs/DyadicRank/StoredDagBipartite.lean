import MathProofs.DyadicRank.StoredDagLower
import MathProofs.DyadicRank.MomentSepRank

/-! On a complete bipartite input the rank bound holds in every
order, including orders that interleave the two parts. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Matrix
open MomentSep (mark outer_step)
open Sparse (host)
variable {n : ℕ}

def across (S : Finset (Fin n)) (x : Fin n) := if x ∈ S then Sᶜ.toList else S.toList

theorem no_loops (S : Finset (Fin n)) (x : Fin n) : x ∉ across S x := by
  by_cases h : x ∈ S <;> simp [across,h]

theorem entries (S : Finset (Fin n)) :
    Arena.entries (across S) = 2*S.card*Sᶜ.card := by
  rw [Arena.entries,← sum_add_sum_compl S]
  have h₁ : (∑ x ∈ S, (across S x).length) = S.card*Sᶜ.card := by
    calc
      _ = ∑ _x ∈ S, Sᶜ.card := sum_congr rfl fun x hx => by rw [across,ite_eq_left hx,length_toList]
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  have h₂ : (∑ x ∈ Sᶜ, (across S x).length) = Sᶜ.card*S.card := by
    calc
      _ = ∑ _x ∈ Sᶜ, S.card := sum_congr rfl fun x hx => by
        rw [across,ite_eq_right (mem_compl.mp hx),length_toList]
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  rw [h₁,h₂]
  ring

theorem cut_two (S s t : Finset (Fin n)) :
    (cut (host (across S)) s t).rank ≤ 2 := by
  rw [rank_cut]
  let u := fun i : s => mark S i.val
  let v := fun j : t => mark Sᶜ j.val
  let w := fun i : s => mark Sᶜ i.val
  let z := fun j : t => mark S j.val
  have he : (host (across S)).submatrix (fun i : s => i.val) (fun j : t => j.val) =
      vecMulVec u v + vecMulVec w z := by
    ext i j
    change host (across S) i.val j.val = u i * v j + w i * z j
    by_cases hi : i.val ∈ S <;> by_cases hj : j.val ∈ S <;>
      simp [host,across,u,v,w,z,mark,hi,hj]
  rw [he]
  exact (outer_step _ w z).trans (Nat.succ_le_succ (rank_vecMulVec_le u v))

theorem rank_two (S : Finset (Fin n)) (d : ℕ) (vs : List (Fin n)) :
    bounded (host (across S)) 2 d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih => exact fun _ => ⟨cut_two S _ _,cut_two S _ _,ih _,ih _⟩

end DyadicRank.StoredDag
