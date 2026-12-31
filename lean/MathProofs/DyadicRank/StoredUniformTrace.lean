import MathProofs.DyadicRank.Profiles

/-! The two parents of a fresh result may coincide. Restrict the
pairing to the live set, so walking back never clears a spent adjoint.
Other words of the heap need no tangent or adjoint invariant. -/
namespace DyadicRank.StoredUniform
open Finset
variable {K : Type} [CommRing K]

structure Record (K : Type) where
  dst : ℕ
  x : ℕ
  y : ℕ
  coeff : Option K

def gains (v : ℕ → K) (r : Record K) : K × K :=
  match r.coeff with
  | none => (v r.y, v r.x)
  | some c => (1,c)

def differential (v d : ℕ → K) (r : Record K) : K :=
  d r.x * (gains v r).1 + d r.y * (gains v r).2

def pull (v g : ℕ → K) (r : Record K) :=
  let w := gains v r
  Tape.bump (Tape.bump g r.x (w.1 * g r.dst)) r.y (w.2 * g r.dst)

def pair (s : Finset ℕ) (d g : ℕ → K) := ∑ i ∈ s, d i * g i

theorem pair_bump {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) (d g : ℕ → K) (w : K) :
    pair s d (Tape.bump g j w) = pair s d g + d j*w := by
  have h (i : ℕ) : d i * Tape.bump g j w i = d i*g i + if i = j then d i*w else 0 := by
    by_cases hi : i = j
    · subst i
      simp [Tape.bump,mul_add]
    · simp [Tape.bump,hi]
  simp [pair,h,sum_add_distrib,hj]

theorem pair_pull {s : Finset ℕ} {r : Record K} {v d : ℕ → K} (g : ℕ → K)
    (hx : r.x ∈ s) (hy : r.y ∈ s) (hj : r.dst ∉ s)
    (hd : d r.dst = differential v d r) :
    pair s d (pull v g r) = pair (insert r.dst s) d g := by
  dsimp only [pull]
  rw [pair_bump hy,pair_bump hx,pair,pair,sum_insert hj,hd,differential]
  ring

end DyadicRank.StoredUniform
