import MathProofs.DyadicRank.StoredBitTerms
import MathProofs.DyadicRank.StoredBitCombined

/-! A graph-level contract for the supplied prefix. Grouped masses may
still include collisions between different middle blocks. Their
cancellation and the signed range are conclusions of this theorem. -/
noncomputable section
namespace DyadicRank.StoredBit.Shape
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open DyadicRank.StoredBit.Stream
open Pattern (Role Host Weight atSite target terms)

variable (s : Shape) (f : Plan) (b : Bank) {m : ℕ}

def graphPrefix (N : Host s.n) (z : Weight s.p s.n)
    (sites : Fin m → Role s.p × Fin s.n) (q : ℕ) :=
  legal (f.body q) ∧ ∀ i : Fin m, f.site q i ∈ leaves (f.body q) ∧
    ∀ a ∈ partitions s.p, f.source q a ∈ live (f.body q) ∧
      mark (f.site q i) (f.body q) (f.source q a) =
        ((Raw.mass (Pattern.grouped (atSite N (sites i)) a) z : ℤ) : ZMod q)

theorem graph_pins (N : Host s.n) (hN : ∀ x, x ∉ N x)
    (z : Weight s.p s.n) (hz : ∀ j, (z j).natAbs ≤ s.M)
    (sites : Fin m → Role s.p × Fin s.n)
    (h : ∀ q ∈ s.screened, s.graphPrefix f N z sites q ∧ s.need f q ≤ s.cells ∧
      s.need f q * s.machine.word ≤ b.size) (i : Fin m) :
    Pins.read s.radius (s.pinScan m (s.pairs f b)) i =
      (target N z (sites i), s.machine.word) := by
  let ts : ℕ → Mix.Terms := fun j =>
    if hj : j < m then terms (atSite N (sites ⟨j, hj⟩)) z else []
  have he (j : ℕ) (hj : j < m) :
      ts j = terms (atSite N (sites ⟨j, hj⟩)) z := by simp [ts, hj]
  have hd (j : ℕ) (hj : j < m) :
      Mix.distinctSum (ts j) = target N z (sites ⟨j, hj⟩) := by
    rw [he j hj, Pattern.distinct_target hN]
  have ht : ∀ j < m, ∀ a ∈ ts j, a.1.length = s.p := by
    intro j hj
    rw [he j hj]
    exact Pattern.lengths _ _
  have hb : ∀ j < m, |Mix.distinctSum (ts j)| ≤ s.radius := by
    intro j hj
    rw [hd j hj, Pattern.target]
    exact (Raw.mass_bound _ z).trans (Int.ofNat_le.mpr (Pattern.radius_le s z hz))
  suffices h' : ∀ q ∈ s.screened, s.realizes f ts m q ∧ s.need f q ≤ s.cells ∧
      s.need f q * s.machine.word ≤ b.size by
    rw [s.serve f b ht hb h' i i.isLt, hd i i.isLt]
  intro q hq
  obtain ⟨⟨hl, hs⟩, hc⟩ := h q hq
  refine ⟨⟨hl, ?_⟩, hc⟩
  intro j hj
  obtain ⟨hi, hw⟩ := hs ⟨j, hj⟩
  refine ⟨hi, fun a ha => ⟨(hw a ha).1, ?_⟩⟩
  rw [he j hj, Pattern.branch_mass]
  exact (hw a ha).2

end DyadicRank.StoredBit.Shape
