import MathProofs.DyadicRank.StoredUniformTrace

/-! Newest record first. The input set includes literal cells,
whose tangents are zero. The hypothesis on d is exactly the
forward tangent recurrence for each kind of record. -/
namespace DyadicRank.StoredUniform
open Finset
variable {K : Type} [CommRing K]

inductive Valid (v d : ℕ → K) (inputs : Finset ℕ) :
    List (Record K) → Finset ℕ → Prop where
  | nil : Valid v d inputs [] inputs
  | cons {rs : List (Record K)} {s : Finset ℕ} {r : Record K} :
      Valid v d inputs rs s → r.x ∈ s → r.y ∈ s → r.dst ∉ s →
      d r.dst = differential v d r → Valid v d inputs (r::rs) (insert r.dst s)

def sweep (v : ℕ → K) : List (Record K) → (ℕ → K) → ℕ → K
  | [], g => g
  | r::rs, g => sweep v rs (pull v g r)

variable {v d : ℕ → K} {inputs s : Finset ℕ} {rs : List (Record K)}

theorem sweep_pair (h : Valid v d inputs rs s) (g : ℕ → K) :
    pair inputs d (sweep v rs g) = pair s d g := by
  induction h generalizing g with
  | nil => rfl
  | cons _ hx hy hj hd ih =>
    rw [sweep, ih]
    exact pair_pull g hx hy hj hd

def seed (k : ℕ) (K : Type) [One K] [Zero K] : ℕ → K :=
  fun i => if i = k then 1 else 0

theorem sweep_spec (h : Valid v d inputs rs s) {k : ℕ} (hk : k ∈ s) :
    pair inputs d (sweep v rs (seed k K)) = d k := by
  rw [sweep_pair h]
  simp [pair,seed,mul_ite,hk]

theorem pin (h : Valid v d inputs rs s) {k i : ℕ} (hk : k ∈ s) (hi : i ∈ inputs)
    (hd : ∀ j ∈ inputs, d j = if j = i then v j else 0) :
    v i * sweep v rs (seed k K) i = d k := by
  have he := sweep_spec h hk
  unfold pair at he
  rw [sum_congr (rfl : inputs = inputs)
    (fun j hj => congrArg (fun a => a * sweep v rs (seed k K) j) (hd j hj))] at he
  simpa [ite_mul,hi] using he

end DyadicRank.StoredUniform
