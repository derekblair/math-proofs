import MathProofs.DyadicRank.StoredPadBudget

/-! One request per field on nonempty hosts. For an empty host the
constant zero program suffices and no anchor needs to be chosen. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Family)
open Route (Input)
open MomentLocal (quota quota_base)
variable {n p r H b : ℕ} {N : Input n}

abbrev Builder (n p : ℕ) := Order (Fin n) → Input n → Family n p

def Supplies (F : Builder n p) (r H b : ℕ) : Prop :=
  ∀ (o : Order (Fin n)) (N : Input n), (∀ x, x ∉ N x) →
    bounded (Sparse.host N) r (depth o) o.vertices →
    ∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 →
      StoredBuild.Independent N (quota n (Arena.entries N) r p * H) q.val (F o N q)

def family (o : Order (Fin n)) (N : Input n) (F : Builder (n+n) p) : Family n p :=
  if hn : 0 < n then
    let a : Fin n := ⟨0,hn⟩
    let P := F (order o) (hostList N a)
    fun q => reduce a (P q)
  else fun _ => empty n p

theorem coefficient_pos (p H : ℕ) : 0 < coefficient p H := by
  unfold coefficient
  dsimp only
  refine Nat.mul_pos (Nat.succ_pos _) ?_
  cases p with
  | zero => exact Nat.succ_pos 0
  | succ p => exact Nat.succ_pos _

theorem family_valid (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    {F : Builder (n+n) p} (hf : Supplies F r H b) (q : Radix.PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) :
    StoredPhysical.Valid N (quota n (Arena.entries N) r p * coefficient p H) q.val
      (family o N F q) := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    rw [family,dite_eq_left h]
    exact valid a hr hp (hf (order o) _ (loopless a hn) (rank_bound o a hr ha) q hq ho)
  · rw [family,dite_eq_right h]
    have hu := Nat.mul_pos ((Nat.succ_pos n).trans_le (quota_base n (Arena.entries N) hr hp).1)
      (coefficient_pos p H)
    refine ⟨?_,(empty_fits n p).1,hu,hu⟩
    intro v
    refine ((empty_eq v) (Tape.Formula.initial _ v) (fun _ => rfl)).2.trans ?_
    rw [StoredCut.apply_poly]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    exact (h (Nat.zero_lt_of_lt x.isLt)).elim

end DyadicRank.StoredPad
