import MathProofs.DyadicRank.StoredBuildBlock
import MathProofs.DyadicRank.StoredChainIndex
import MathProofs.DyadicRank.StoredCutSieve

/-! Compile the collision recursion on syntax. The free branch prepends
one independent row to the continuation. Each subtraction first builds
the sum of merged branches, including its initial zero. -/
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
open StoredChain (Inputs)
open Sieve.Pinned.Discovery (ids)
variable {I V R : Type} [CommRing R] {j : ℕ}

def sieveSum (f : Fin j → Block I) : List (Fin j) → Block I
  | [] => .zero
  | i::is => .add (sieveSum f is) (f i)

def sieve : (j : ℕ) → Inputs V I j → (List (V → Formula I) → Block I) → Block I
  | 0, _, F => F []
  | j+1, w, F =>
    let free := sieve j (fun i => w i.succ) (fun zs => F (w 0 :: zs))
    let merged := sieveSum (fun i => sieve j (combine w i) F) (List.finRange j)
    .add free (.neg merged)

theorem sieveSum_eval (v : I → R) (f : Fin j → Block I) :
    Block.eval v (sieveSum f (List.finRange j)) = ∑ i, Block.eval v (f i) := by
  have aux (xs : List (Fin j)) :
      Block.eval v (sieveSum f xs) = (xs.map fun i => Block.eval v (f i)).sum := by
    induction xs with
    | nil => simp [sieveSum,Block.eval]
    | cons i xs ih => simp [sieveSum,Block.eval,ih,add_comm]
  rw [aux,← List.sum_toFinset _ (List.nodup_finRange j),ids]

theorem sieve_merge (v : I → R) (w : Inputs V I (j+1)) (i : Fin j) :
    (fun k x => value v (combine w i k x)) = mergeRole (fun k x => value v (w k x)) i := by
  funext k x
  by_cases he : i = k <;> simp [combine,mergeRole,value,he]

theorem sieve_eval (v : I → R) (j : ℕ) (w : Inputs V I j)
    (F : List (V → Formula I) → Block I) (G : List (V → R) → R)
    (hf : ∀ zs, Block.eval v (F zs) = G (zs.map fun z x => value v (z x))) :
    Block.eval v (sieve j w F) = StoredJet.eliminate j (fun i x => value v (w i x)) G := by
  induction j generalizing F G with
  | zero => exact hf []
  | succ j ih =>
    have head := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs))
      (fun zs => G ((fun x => value v (w 0 x)) :: zs)) (fun zs => hf (w 0 :: zs))
    have tail (i : Fin j) :
        Block.eval v (sieve j (combine w i) F) =
          StoredJet.eliminate j (mergeRole (fun k x => value v (w k x)) i) G := by
      rw [ih (combine w i) F G hf,sieve_merge]
    simp only [sieve,Block.eval,head,sieveSum_eval,tail,StoredJet.eliminate,sub_eq_add_neg]

end DyadicRank.StoredBuild
