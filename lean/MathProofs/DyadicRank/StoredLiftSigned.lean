import MathProofs.DyadicRank.StoredLiftGraph

/-! Reconstruct signed answers from the screened list on the original
dimensions. The doubled runs may have different bodies at every prime.
The reconstruction here is the mathematical signed CRT. -/
noncomputable section
namespace DyadicRank.StoredLift
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit
open StoredBit.Stream (Code cursor)

structure Family (s : Shape) where
  anchor : Fin s.n
  body : (q : ℕ) → Code (ZMod q)
  out : ℕ → ℕ

variable {s : Shape} (f : Family s) (z : Pattern.Weight s.p s.n) (b : Bank) (w : ℕ)

def instanceAt (q : ℕ) : Plan q := ⟨s.n,s.p,f.anchor,f.body q,f.out q⟩

def signed (j : Request s.p s.n) :=
  signedCRT s.screened s.screen_range.1 s.radius fun q =>
    observe (weights q z) (execute (instanceAt f q) (weights q z) b w) j

theorem signed_spec (N : Pattern.Host s.n) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M)
    (h : ∀ q ∈ s.screened,
      let c := instanceAt f q
      supplied c ∧ grouped c N z ∧ q < 2^w ∧ cursor (c.body ++ blank c) < 2^w ∧
      cursor (c.body ++ blank c)*w ≤ b.size) (j : Request s.p s.n) :
    signed f z b w j = target N z j := by
  have ha : |target N z j| ≤ s.radius := by
    refine le_trans ?_ (Int.ofNat_le.mpr (Pattern.radius_le s z hz))
    cases j with
    | none => exact Raw.mass_bound (Raw.maps (Pattern.edges s.p) N true) z
    | some j => exact Raw.mass_bound (Raw.pinned (Raw.maps (Pattern.edges s.p) N true) j.1 j.2) z
  refine signedCRT_exact _ _ (fun q hq => (s.screened_fit hq).1.ne_zero)
    _ s.screen_range.2.1 _ _ ha ?_
  intro q hq
  letI : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  obtain ⟨hs,hg,hw,hc,hb⟩ := h q hq
  exact graph (instanceAt f q) N hN z hs hg b hw hc hb j

end DyadicRank.StoredLift
