import MathProofs.DyadicRank.StoredLiftController
import MathProofs.DyadicRank.StoredBitTerms

/-! A single graph contract for the total and all weighted pins.
Only grouped forward evaluations are premises. The contract never
refers to a reverse pass or to distinct middle images. -/
noncomputable section
namespace DyadicRank.StoredLift
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit
open StoredBit.Stream (cursor)
open scoped Classical
variable {n p q w : ℕ}

abbrev Request (p n : ℕ) := Option (Pattern.Role p × Fin n)

def number : Pattern.Role p → ℕ
  | none => 0
  | some none => 1
  | some (some i) => i.val + 2

def weights (q : ℕ) (z : Pattern.Weight p n) : Weight q := fun i =>
  if hx : i.2 < n then
    let x : Fin n := ⟨i.2,hx⟩
    if i.1 = 0 then (z (none,x) : ZMod q)
    else if i.1 = 1 then (z (some none,x) : ZMod q)
    else if hr : i.1 - 2 < p then (z (Pattern.mid ⟨i.1-2,hr⟩,x) : ZMod q)
    else 0
  else 0

theorem weights_at (q : ℕ) (z : Pattern.Weight p n) (a : Pattern.Role p) (x : Fin n) :
    weights q z (number a,x.val) = (z (a,x) : ZMod q) := by
  rcases a with _|(_|i)
  · simp [weights,number]
  · simp [weights,number]
  · simp [weights,number,Pattern.mid]

def direction (v : Weight q) (j : Pattern.Role p × Fin n) : Weight q :=
  let a := (number j.1,j.2.val)
  fun i => if i = a then v a else 0

def domain (p : ℕ) (N : Pattern.Host n) : Request p n → Finset (Pattern.Label p n)
  | none => Pattern.loose p N
  | some j => Pattern.atSite N j

def target (N : Pattern.Host n) (z : Pattern.Weight p n) : Request p n → ℤ
  | none => Raw.mass (Raw.maps (Pattern.edges p) N true) z
  | some j => Pattern.target N z j

theorem cancel {N : Pattern.Host n} (hN : ∀ x, x ∉ N x)
    (z : Pattern.Weight p n) (j : Request p n) (f : List ℕ → ZMod q)
    (h : ∀ u ∈ partitions p,
      f u = ((Raw.mass (Pattern.grouped (domain p N j) u) z : ℤ) : ZMod q)) :
    total (partitions p) f = (target N z j : ZMod q) := by
  have he : Mix.distinctSum (Pattern.terms (domain p N j) z) = target N z j := by
    cases j with
    | none =>
      exact (Pattern.distinct_mass (Pattern.loose p N) z).trans
        (congrArg (fun A => Raw.mass A z) (Pattern.tighten hN p))
    | some j => exact Pattern.distinct_target hN z j
  rw [total,← he,← Mix.weighted_sum (ZMod q) p _ (Pattern.lengths _ _)]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  rw [h u hu,Pattern.branch_mass]

variable (c : Plan q) (v : Weight q)

def forward : Request c.p c.n → List ℕ → ZMod q
  | none => primal c v
  | some j => deriv c v (direction v j)

def observe (a : ZMod q × Updates q) : Request p n → ZMod q
  | none => a.1
  | some j => applyTo (direction v j) a.2

def grouped (N : Pattern.Host c.n) (z : Pattern.Weight c.p c.n) :=
  ∀ j, ∀ u ∈ partitions c.p, forward c (weights q z) j u =
    ((Raw.mass (Pattern.grouped (domain c.p N j) u) z : ℤ) : ZMod q)

theorem graph [NeZero q] (N : Pattern.Host c.n) (hN : ∀ x, x ∉ N x)
    (z : Pattern.Weight c.p c.n) (h : supplied c) (hg : grouped c N z)
    (b : Bank) (hq : q < 2^w) (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size) (j : Request c.p c.n) :
    observe (weights q z) (execute c (weights q z) b w) j = (target N z j : ZMod q) := by
  obtain ⟨ht,hd,_⟩ := controller c (weights q z) h b hq hc hb
  refine Eq.trans ?_ (cancel hN z j (forward c (weights q z) j) (hg j))
  cases j with
  | none => exact ht
  | some j => exact hd (direction (weights q z) j)

end DyadicRank.StoredLift
