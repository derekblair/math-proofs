import MathProofs.DyadicRank.StoredBuildSieveRoot

/-! The unique branch with no merge has coefficient one.
Changing only its return changes the entire sieve by that difference. -/
namespace DyadicRank.StoredBuild
open Tape (Formula)
open StoredChain (Inputs)
variable {I V R : Type} [CommRing R]

def freeRows : (j : ℕ) → Inputs V I j → List (V → Formula I)
  | 0, _ => []
  | j+1, w => w 0 :: freeRows j (fun i => w i.succ)

theorem freeRows_length (j : ℕ) (w : Inputs V I j) : (freeRows j w).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [freeRows,List.length_cons,ih]

theorem sieve_congr (j : ℕ) (w : Inputs V I j)
    (F G : List (V → Formula I) → Block I) (h : ∀ zs, zs.length ≤ j → F zs = G zs) :
    sieve j w F = sieve j w G := by
  induction j generalizing F G with
  | zero => exact h [] le_rfl
  | succ j ih =>
    have hf := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => G (w 0 :: zs))
      (fun zs hl => h _ (Nat.succ_le_succ hl))
    have hm : (fun i => sieve j (Tape.Formula.combine w i) F) =
        fun i => sieve j (Tape.Formula.combine w i) G :=
      funext fun i => ih _ F G (fun zs hl => h zs (by omega))
    rw [sieve,sieve,hf,hm]

theorem sole (v : I → R) (j : ℕ) (w : Inputs V I j)
    (F G : List (V → Formula I) → Block I) (h : ∀ zs, zs.length < j → F zs = G zs) :
    Block.eval v (sieve j w F) - Block.eval v (sieve j w G) =
      Block.eval v (F (freeRows j w)) - Block.eval v (G (freeRows j w)) := by
  induction j generalizing F G with
  | zero => rfl
  | succ j ih =>
    have hf := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun zs => G (w 0 :: zs))
      (fun zs hl => h _ (Nat.succ_lt_succ hl))
    have hm : (fun i => sieve j (Tape.Formula.combine w i) F) =
        fun i => sieve j (Tape.Formula.combine w i) G :=
      funext fun i => sieve_congr j _ F G (fun zs hl => h zs (Nat.lt_succ_of_le hl))
    rw [sieve,sieve,hm,Block.eval,Block.eval,freeRows]
    refine Eq.trans ?_ hf
    abel

end DyadicRank.StoredBuild
