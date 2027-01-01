import MathProofs.DyadicRank.StoredBitPattern

/-! Realize the abstract list of summands with a pinned raw-list
assignment set. The arbitrary ordering of the list drops out of both
mass identities. It is not an input required by the physical program. -/
noncomputable section
namespace DyadicRank.StoredBit.Pattern
open Finset
open scoped Classical
variable {p n : ℕ}

def terms (A : Finset (Label p n)) (z : Weight p n) : Mix.Terms :=
  A.toList.map fun f => (images f, ∏ i, z (i, f i))

theorem lengths (A : Finset (Label p n)) (z : Weight p n) :
    ∀ a ∈ terms A z, a.1.length = p := by
  intro a ha
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp ha
  exact List.length_ofFn

theorem distinct_mass (A : Finset (Label p n)) (z : Weight p n) :
    Mix.distinctSum (terms A z) =
      Raw.mass (A.filter fun f => (images f).Nodup) z := by
  simp only [Mix.distinctSum, terms, List.map_map, Function.comp_def, Finset.sum_map_toList,
    Raw.mass, Finset.sum_filter]

def grouped (A : Finset (Label p n)) (w : List ℕ) :=
  A.filter (fun f => Mix.Compatible w (images f))

theorem branch_mass (q : ℕ) (A : Finset (Label p n)) (z : Weight p n) (w : List ℕ) :
    Mix.branch (ZMod q) (terms A z) w = ((Raw.mass (grouped A w) z : ℤ) : ZMod q) := by
  simp only [Mix.branch, terms, List.map_map, Function.comp_def, Finset.sum_map_toList,
    Raw.mass, grouped, Finset.sum_filter, Int.cast_sum, apply_ite (Int.cast : ℤ → ZMod q),
    Int.cast_zero]

def atSite (N : Host n) (j : Role p × Fin n) := Raw.pinned (loose p N) j.1 j.2

def target (N : Host n) (z : Weight p n) (j : Role p × Fin n) :=
  Raw.mass (Raw.pinned (Raw.maps (edges p) N true) j.1 j.2) z

theorem distinct_target {N : Host n} (hN : ∀ x, x ∉ N x) (z : Weight p n)
    (j : Role p × Fin n) :
    Mix.distinctSum (terms (atSite N j) z) = target N z j := by
  rw [distinct_mass, target, ← tighten hN, atSite, Raw.pinned, Raw.pinned]
  congr 1
  ext f
  simp only [mem_filter, and_left_comm, and_comm]

theorem radius_le (s : Shape) (z : Weight s.p s.n) (hz : ∀ j, (z j).natAbs ≤ s.M) :
    Raw.radius z ≤ s.radius := by
  have hw : univ.sup (fun j => (z j).natAbs) ≤ s.M := Finset.sup_le fun j _ => hz j
  have hc : Fintype.card (Role s.p) = 2 + s.p := by
    simp only [Role, Fintype.card_option, Fintype.card_fin]
    omega
  rw [Raw.radius, Fintype.card_fun, hc, Fintype.card_fin, Shape.radius, Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)

end DyadicRank.StoredBit.Pattern
