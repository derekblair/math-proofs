import UnrootedKey
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace SumnerUnrooted
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- For a finite connected graph this is the usual maximum finite distance. -/
noncomputable def eccentricity (G : SimpleGraph V) (p : V) : Nat :=
  sSup (Set.range (G.dist p))

def Center (G : SimpleGraph V) (p : V) : Prop :=
  ∀ v, eccentricity G p ≤ eccentricity G v

theorem graphIso_dist (F : G ≃g H) (x y : V) :
    G.dist x y = H.dist (F x) (F y) := by
  rw [dist_eq_sInf, dist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.map F.toHom, Walk.length_map _ _⟩
  · rintro ⟨w,rfl⟩
    let u := (w.map F.symm.toHom).copy (F.symm_apply_apply x) (F.symm_apply_apply y)
    exact ⟨u, by simp [u]⟩

theorem graphIso_eccentricity (F : G ≃g H) (p : V) :
    eccentricity G p = eccentricity H (F p) := by
  unfold eccentricity
  congr 1
  ext n
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨F q,(graphIso_dist F p q).symm⟩
  · rintro ⟨q,rfl⟩
    refine ⟨F.symm q, ?_⟩
    rw [graphIso_dist F p (F.symm q), F.apply_symm_apply]

theorem graphIso_center (F : G ≃g H) (p : V) :
    Center G p ↔ Center H (F p) := by
  constructor
  · intro h q
    rw [← F.apply_symm_apply q, ← graphIso_eccentricity F p, ← graphIso_eccentricity F (F.symm q)]
    exact h (F.symm q)
  · intro h q
    rw [graphIso_eccentricity F p, graphIso_eccentricity F q]
    exact h (F q)

theorem center_exists (G : SimpleGraph V) [Nonempty V] : ∃ p, Center G p := by
  have ne : (Set.range (eccentricity G)).Nonempty :=
    Set.range_nonempty _
  obtain ⟨p,hp⟩ := Nat.sInf_mem ne
  exact ⟨p, fun q => hp.symm ▸ Nat.sInf_le (Set.mem_range_self q)⟩

noncomputable def centerKey [Finite V] (T : OrientedTree V) : Nat :=
  selectedKey T (Center T.graph)

/-- The center-restricted key is complete for the same equivalence as the
all-root key. This does not assert equality of the two numeral values. -/
theorem centerKey_iff_iso_reverse [Finite V] [Finite W] (T : OrientedTree V) (U : OrientedTree W) :
    centerKey T = centerKey U ↔ IsoOrReverse T U := by
  letI : Nonempty V := T.tree.isConnected.nonempty
  letI : Nonempty W := U.tree.isConnected.nonempty
  exact selectedKey_iff_iso_reverse T U _ _ (center_exists _) (center_exists _) graphIso_center

theorem centerKey_agrees_on_classes [Finite V] [Finite W] (T : OrientedTree V) (U : OrientedTree W) :
    centerKey T = centerKey U ↔ canonicalKey T = canonicalKey U :=
  (centerKey_iff_iso_reverse T U).trans (canonicalKey_iff_iso_reverse T U).symm

#print axioms centerKey_iff_iso_reverse
#print axioms centerKey_agrees_on_classes
end SumnerUnrooted
