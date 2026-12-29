import MathProofs.DyadicRank.StoredPadNeg
import MathProofs.DyadicRank.StoredPadSize

/-! The continuation consumes the rows saved by free choices. A
collision merges the head into a pending row and changes the sign. -/
noncomputable section
namespace DyadicRank.StoredPad
open Tape (Formula)
open Tape.Formula (combine value)
open StoredJet (Program Site)
open StoredChain (Inputs)
variable {n p j L M : ℕ} {R : Type} [CommRing R] {v : Site n p → R}

def Works (P : Program n p) (v : Site n p → R) (z : R) (L : ℕ) : Prop :=
  Computes P v z ∧ Fits P L

theorem Works.raise {P : Program n p} {z : R} (h : Works P v z L) (hl : L ≤ M) :
    Works P v z M :=
  ⟨h.1,h.2.1,h.2.2.1.trans hl,h.2.2.2.trans hl⟩

def acc (f : Fin j → Program n p) : List (Fin j) → Program n p
  | [] => empty n p
  | i::is => plus (acc f is) (f i)

def build : (j : ℕ) → Inputs (Fin n) (Site n p) j →
    (List (Fin n → Formula (Site n p)) → Program n p) → Program n p
  | 0, _, F => F []
  | j+1, w, F =>
    let top := build j (fun i => w i.succ) (fun zs => F (w 0 :: zs))
    let rest := acc (fun i => build j (combine w i) F) (List.finRange j)
    plus top (minus rest)

theorem acc_spec (f : Fin j → Program n p) (g : Fin j → R)
    (hf : ∀ i, Works (f i) v (g i) L) :
    Works (acc f (List.finRange j)) v (∑ i, g i) (1+j*(L+1)) := by
  have aux (xs : List (Fin j)) : Works (acc f xs) v (xs.map g).sum (1+xs.length*(L+1)) := by
    induction xs with
    | nil =>
      simp only [acc,List.map_nil,List.sum_nil,List.length_nil,zero_mul,add_zero]
      exact ⟨empty_eq v,empty_fits n p⟩
    | cons i xs ih =>
      rw [acc,List.map_cons,List.sum_cons,add_comm (g i),List.length_cons,Nat.succ_mul]
      refine ⟨plus_eq ih.1 (hf i).1,?_⟩
      rw [show 1+(xs.length*(L+1)+(L+1)) = 1+xs.length*(L+1)+L+1 by omega]
      exact plus_fits ih.2 (hf i).2
  have h := aux (List.finRange j)
  rw [← List.sum_toFinset _ (List.nodup_finRange j),Sieve.Pinned.Discovery.ids,
    List.length_finRange] at h
  exact h

end DyadicRank.StoredPad
