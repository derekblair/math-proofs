import MathProofs.DyadicRank.ReadTree
import MathProofs.DyadicRank.Certified

/-! A reusable host and its integer projections. One prime list
selects all the bases. The other is generated from the stored divisors
and passed to the sieve with primality proofs erased at runtime. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Sieve
variable {n : ℕ} {N : Input n} {o : Order (Fin n)} {v : Image n}

structure Archive (o : Order (Fin n)) where
  host : Image n
  factors : Forest (depth o) o.vertices

def freeze (o : Order (Fin n)) (v : Image n) : Archive o :=
  ⟨v,(prepare (shared n) v.mem (depth o) o.vertices v.root).saved⟩

def build (o : Order (Fin n)) (N : Input n) := freeze o (restore n (Arena.compile o N))

def divisor (a : Archive o) := max 1 (product (depth o) o.vertices a.factors)

theorem positive (a : Archive o) : 0 < divisor a := Nat.lt_of_succ_le (le_max_left _ _)

theorem divisor_spec (e : Ready o N v) :
    divisor (freeze o v) = Arena.avoid v o := by
  simp only [divisor,freeze,product_eq e.tree,Arena.avoid,Arena.exclusions_eq _ _ _ e.tree]

def fieldStore (a : Archive o) (K : Type) [Field K] :=
  openTree K a.host (depth o) o.vertices a.host.root a.factors

theorem fieldStore_eq (e : Ready o N v) (K : Type) [Field K] :
    fieldStore (freeze o v) K = assemble K v (depth o) o.vertices v.root :=
  (openTree_eq K e e.tree).trans (assemble_eq K e _ _ _ e.tree).symm

def oracle (a : Archive o) (R M : ℕ) (u z : Weight (Fin n)) {p : ℕ}
    (w : Fin p → Weight (Fin n)) : Radix.Oracle := fun q hp =>
  letI : Fact q.Prime := ⟨hp⟩
  let t := fieldStore a (ZMod q)
  WordSieve.onLeaf (max (WordSieve.bits n M p) (Nat.clog 2 q)) q M
    (WordSieve.onStore o q R t) u z w

theorem oracle_eq (e : Ready o N v) (R M : ℕ) (u z : Weight (Fin n)) {p : ℕ}
    (w : Fin p → Weight (Fin n)) (q : ℕ) (hp : q.Prime) :
    oracle (freeze o v) R M u z w q hp = WordSieve.trial v o R M u z w q := by
  let : Fact q.Prime := ⟨hp⟩
  simp only [oracle,fieldStore_eq e,WordSieve.trial,dite_eq_left hp,
    WordSieve.evaluate,WordSieve.leaf]

def solve (σ : PrimeTable.Screening) (a : Archive o) (R M : ℕ) (u z : Weight (Fin n)) {p : ℕ}
    (w : Fin p → Weight (Fin n)) :=
  Radix.generate σ _ (positive a) (WordSieve.bits n M p) (WordSieve.wide n M p)
    (WordSieve.bound n M p) (oracle a R M u z w)

theorem solve_eq (σ : PrimeTable.Screening) (e : Ready o N v) (R M : ℕ) (u z : Weight (Fin n))
    {p : ℕ} (w : Fin p → Weight (Fin n)) :
    let t := WordSieve.solve v o R M u z w
    solve σ (freeze o v) R M u z w = (t.1,t.2+
      (σ.run (Arena.avoid v o) (Radix.requests (WordSieve.bound n M p))).2) := by
  rw [solve,Radix.generate_eq σ _ _ _ _ _ _ _ (oracle_eq e R M u z w),divisor_spec e]
  rfl

end DyadicRank.Cache
