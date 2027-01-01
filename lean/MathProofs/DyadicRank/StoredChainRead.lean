import MathProofs.DyadicRank.StoredChainTable
import MathProofs.DyadicRank.StoredChainFold

/-! Substitute saved values into a difference. The lower and upper
rows are indexed by the actual endpoints, even when a weight is zero. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula
open Route (Input Panel)
open StoredJet (Site)
open Sieve.Pinned (allowed middleInputs)
open Sieve.Pinned.Discovery (prepare keys_spec mem_keys)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

def view (b : Panel n) (v : Site n p → R) : Wire n p → R :=
  Sum.elim v (fun c => value v (table b p c))

def diff (x y : Fin n) (t : Fin (boxes p)) : Expr n p :=
  node false (.leaf (.inr (cell false t x))) (node true (.leaf (.inr (cell true t y))) (.lit (-1)))

theorem diff_value (h : Law N) (v : Site n p → R) {x y : Fin n} (hy : y ∈ N x)
    (t : Fin (boxes p)) :
    value (view (prepare N).1 v) (diff x y t) =
      ∑ a ∈ allowed N x y, value v (headRow n p t a) := by
  have hm : y ∉ Sieve.Pinned.Discovery.keys (prepare N).1 y :=
    fun he => h.1 y ((mem_keys N y y).mp he)
  have hd := List.nodup_cons.mpr ⟨hm,(keys_spec N y).1⟩
  change value v (table (prepare N).1 p (cell false t x)) +
    value v (table (prepare N).1 p (cell true t y)) * ((-1 : ℤ) : R) = _
  rw [Int.cast_neg,Int.cast_one,mul_neg_one,← sub_eq_add_neg,at_cell,at_cell,
    value_collect,value_collect]
  simp only [images,Bool.false_eq_true,ite_false,ite_true]
  rw [← List.sum_toFinset _ (keys_spec N x).1,← List.sum_toFinset _ hd,
    List.toFinset_cons,(keys_spec N x).2,(keys_spec N y).2]
  exact difference h hy (fun a => value v (headRow n p t a))

theorem middle_value (h : Law N) (v : Site n p → R) {x y : Fin n} (hy : y ∈ N x) :
    value (view (prepare N).1 v) (fold p (diff x y)) = StoredQuot.middle v (allowed N x y) := by
  rewrite [fold_value v _ (allowed N x y) p (middleInputs n p) _ (diff_value h v hy),value_inject]
  rfl

end DyadicRank.StoredChain
