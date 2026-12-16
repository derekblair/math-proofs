import MathProofs.DyadicRank.FermatRemainders
import MathProofs.DyadicRank.FermatFrames
import MathProofs.DyadicRank.NewtonFrames
import MathProofs.DyadicRank.FermatProducts

/-! The trees and the screen of Sections 24 to 26 run by the framed recursions
of `FermatFrames` and `NewtonFrames`. Every product then carries its cells with
the traffic, addresses, control and frames of the multiplication recursion, and
every remainder also carries those of the division recursion outside its
products. The common rate is
`Newton.framedRate Fermat.framedRate S = 187200 S (⌈log₂ 36S⌉+2)^2 + 3044 S`,
which is again a `Batch.Rate` above `S (⌈log₂ S⌉+1)`. Beyond the marking
allowance the screen with its layout stays within `(8C+43)` times that rate, and
the product tree and the exclusion product stay within their earlier bounds at
`Fermat.framedRate`. -/
noncomputable section
namespace DyadicRank

/-- Newton division on the framed multiplication. -/
def Fermat.framedDivider : Batch.Divider (Newton.framedRate Fermat.framedRate) :=
  Newton.framed Fermat.framed Fermat.framedRate_spec

/-- The common rate of the framed products and remainders. -/
theorem Fermat.framed_rate_eq (S : ℕ) :
    Newton.framedRate Fermat.framedRate S =
      187200 * S * (Nat.clog 2 (36 * S) + 2)^2 + 3044 * S := by
  unfold Newton.framedRate Newton.rate Fermat.framedRate
  ring

/-- The common rate is at least the quasi-linear instance. -/
theorem Fermat.framed_quasi_le (X : ℕ) :
    X * (Nat.clog 2 X + 1) ≤ Newton.framedRate Fermat.framedRate X := by
  unfold Newton.framedRate Newton.rate Fermat.framedRate
  have h₁ : Nat.clog 2 X ≤ Nat.clog 2 (36 * X) := Nat.clog_mono_right 2 (by omega)
  have h₂ : Nat.clog 2 X + 1 ≤ (Nat.clog 2 (36 * X) + 2)^2 := by nlinarith
  have h₃ : X * (Nat.clog 2 X + 1) ≤ 5200 * (36 * X) * (Nat.clog 2 (36 * X) + 2)^2 := by
    calc X * (Nat.clog 2 X + 1) ≤ X * (Nat.clog 2 (36 * X) + 2)^2 := Nat.mul_le_mul_left X h₂
      _ ≤ 5200 * (36 * X) * (Nat.clog 2 (36 * X) + 2)^2 :=
        Nat.mul_le_mul_right _ (by omega)
  omega

/-- The residues of `y` modulo every list entry by the framed recursions. -/
theorem Batch.remainders_framed (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    let D := Newton.framedRate Fermat.framedRate
    (Batch.remaindersRun Fermat.framed Fermat.framedDivider l y).1 = l.map (y % ·) ∧
    (Batch.remaindersRun Fermat.framed Fermat.framedDivider l y).2 ≤
      D (Batch.bits y + ((l.map Batch.bits).sum + 1)) +
        3 * Nat.clog 2 l.length * D (2 * ((l.map Batch.bits).sum + 1)) := by
  obtain ⟨h₁, h₂⟩ := Batch.remaindersRun_spec (Newton.le_framedRate Fermat.framedRate_spec)
    Fermat.framed Fermat.framedDivider l h y
  obtain ⟨h₃, h₄⟩ := Batch.remainders_spec (Newton.framedRate_spec Fermat.framedRate_spec) l h y
  exact ⟨h₁.trans h₃, h₂.trans h₄⟩

/-- The tree screen with its layout, run by the framed recursions. -/
def PrimeTable.framedTree : PrimeTable.Screening :=
  PrimeTable.laidTreeRun Fermat.framed Fermat.framedDivider
    (Newton.le_framedRate Fermat.framedRate_spec) (Newton.framedRate_spec Fermat.framedRate_spec)

/-- The implemented screen returns the sorted primes avoiding `D`. Beyond the
marking allowance its products and remainders, with the cells, traffic,
addresses, control and frames of both recursions and the layout of the trees,
stay within `(8C+43) D(X)` with `D = Newton.framedRate Fermat.framedRate`. -/
theorem PrimeTable.framed_spec (D k : ℕ) :
    let N := PrimeTable.limitFor D k
    let X := Batch.bits D + 2 * PrimeTable.tableBits N
    (PrimeTable.framedTree.run D k).1 = primes D k ∧
    (PrimeTable.framedTree.run D k).2 ≤ PrimeTable.searchColumns N +
      (8 * Nat.clog 2 (N+1) + 43) * Newton.framedRate Fermat.framedRate X := by
  intro N X
  obtain ⟨h₁, h₂⟩ := PrimeTable.framedTree.spec D k
  exact ⟨h₁, h₂.trans (Nat.add_le_add_left (PrimeTable.laid_rate
    (Newton.framedRate_spec Fermat.framedRate_spec) Fermat.framed_quasi_le D N) _)⟩

/-- The product tree over any list, formed by the framed recursion. -/
theorem Batch.products_framed (l : List ℕ) :
    ((Batch.balanced l).prodRun Fermat.framed).1 = l.prod ∧
    ((Batch.balanced l).prodRun Fermat.framed).2 ≤
      Nat.clog 2 l.length * Fermat.framedRate ((l.map Batch.bits).sum + 1) :=
  Batch.products_run Fermat.framedRate_spec Fermat.framed l

namespace Cache
open Arena Route Batch
variable {n : ℕ}

/-- The exclusion product formed by the framed recursion from the archive, with
the traffic, addresses and control of `exclusion_laid`. -/
theorem exclusion_framed (A : ℕ) (o : Order (Fin n)) (N : Input n) (r : ℕ)
    (hr : bounded (Sparse.host N) r (depth o) o.vertices) :
    let a := Arena.compile o N
    let v := restore n a
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    let W := (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) +
      capacity n r (height n) n + 2^height n
    let R := exclusionRun Fermat.framed (depth o) o.vertices z.saved
    R.1 = Sparse.common N (depth o) o.vertices ∧
    R.2 + ((exclusionLog (depth o) o.vertices z.saved).sum +
        A * (exclusionLog (depth o) o.vertices z.saved).length) + (2 * 2^(depth o) - 1) ≤
      3 * height n * Fermat.framedRate W + ((4 * height n + 1) * W + A * (10 * 2^height n)) +
        2 * 2^height n := by
  obtain ⟨h₁, h₂⟩ := exclusion_laid Fermat.framedRate_spec A o N r hr
  exact ⟨(exclusionRun_spec _ _ _ _).1.trans h₁, (exclusionRun_laid _ A _ _ _).trans h₂⟩

end Cache
end DyadicRank
