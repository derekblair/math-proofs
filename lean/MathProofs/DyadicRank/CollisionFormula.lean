import MathProofs.DyadicRank.FormulaSum
import MathProofs.DyadicRank.Bicliques

/-! Generate the distinct-image polynomial on a specified set of allowed
vertices. Only the formula recurs on collisions. Its semantics uses the
full tuple space, with every forbidden image assigned weight zero. -/
noncomputable section
namespace DyadicRank.Tape.Formula
open Finset
variable {I V R : Type} {p : ℕ} [CommRing R]

def combine (w : Fin (p+1) → V → Formula I) (i j : Fin p) (a : V) :=
  if i = j then node true (w 0 a) (w j.succ a) else w j.succ a

def inject (s : Finset V) : (p : ℕ) → (Fin p → V → Formula I) → Formula I
  | 0, _ => .lit 1
  | p+1, w =>
    let free := node true (gather s (w 0)) (inject s p (fun j => w j.succ))
    let collisions := gather univ (fun i : Fin p => inject s p (combine w i))
    node false free (node true collisions (.lit (-1)))

section
variable [DecidableEq V]

def masked (x : I → R) (s : Finset V) (u : V → Formula I) (a : V) : R :=
  if a ∈ s then value x (u a) else 0

theorem masked_combine (x : I → R) (s : Finset V) (w : Fin (p+1) → V → Formula I)
    (i : Fin p) :
    (fun j => masked x s (combine w i j)) = mergeRole (fun j => masked x s (w j)) i := by
  funext j a
  by_cases hj : i = j <;> by_cases ha : a ∈ s <;>
    simp [masked,combine,mergeRole,value,hj,ha]

variable [Fintype V]

theorem value_inject (x : I → R) (s : Finset V) (p : ℕ) (w : Fin p → V → Formula I) :
    value x (inject s p w) = injSum (fun j => masked x s (w j)) := by
  induction p with
  | zero => simp [inject,value,injSum,Function.injective_of_subsingleton]
  | succ p ih =>
    have hs : ∑ a, masked x s (w 0) a = ∑ a ∈ s, value x (w 0 a) := by
      simp [masked,← sum_filter,filter_mem_eq_inter]
    rw [inj_step,hs]
    simp [inject,value,value_gather,ih,masked_combine,sub_eq_add_neg]
end

/-- Coefficient of the linear bound in the number of allowed images
plus one. The second parameter bounds the size of one merged weight. -/
def factor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | p+1, d => d+2 + factor p d + p*(factor p (d+d+1)+1) + 5

private theorem collect_bound (q d p a b : ℕ) :
    (1+q*(d+1)+(q+1)*a+1) + (1+p*((q+1)*b+1)+1+1)+1 ≤
      (q+1)*(d+2+a+p*(b+1)+5) :=
  (Nat.le_add_right _ (6*q+d+1+p*q)).trans_eq (by ring)

theorem size_inject (s : Finset V) (p d : ℕ) (w : Fin p → V → Formula I)
    (h : ∀ j a, (w j a).size ≤ d) :
    (inject s p w).size ≤ (s.card+1)*factor p d := by
  induction p generalizing d with
  | zero => simp [inject,size,factor]
  | succ p ih =>
    have ha := size_gather_le s (w 0) d (h 0)
    have hb := ih d (fun j => w j.succ) (fun j => h _)
    have hm (i : Fin p) := ih (d+d+1) (combine w i) (by
      intro j a
      have h₀ := h 0 a
      have hj := h j.succ a
      unfold combine
      split
      · exact Nat.succ_le_succ (Nat.add_le_add h₀ hj)
      · omega)
    have hc := size_gather_le univ (fun i : Fin p => inject s p (combine w i))
      _ hm
    rw [card_univ,Fintype.card_fin] at hc
    rw [inject,factor]
    simp only [size]
    calc
      _ ≤ (1+s.card*(d+1)+(s.card+1)*factor p d+1) +
            (1+p*((s.card+1)*factor p (d+d+1)+1)+1+1)+1 := by omega
      _ ≤ _ := collect_bound _ _ _ _ _

theorem peak_inject (s : Finset V) (p d : ℕ) (w : Fin p → V → Formula I)
    (h : ∀ j a, (w j a).peak ≤ d) :
    (inject s p w).peak ≤ d+3*p := by
  induction p generalizing d with
  | zero => exact Nat.zero_le _
  | succ p ih =>
    have ha := peak_gather s (w 0) d (h 0)
    have hb := ih d (fun j => w j.succ) (fun j => h _)
    have hm (i : Fin p) := ih (d+1) (combine w i) (by
      intro j a
      unfold combine
      split
      · exact max_le ((h 0 a).trans (Nat.le_succ d)) (Nat.succ_le_succ (h _ a))
      · exact (h _ a).trans (Nat.le_succ d))
    have hc := peak_gather univ (fun i : Fin p => inject s p (combine w i)) _ hm
    simp only [inject,peak]
    omega

end DyadicRank.Tape.Formula
