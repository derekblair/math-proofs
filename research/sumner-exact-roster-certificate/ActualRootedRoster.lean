import RootedEnumerator
import UnrootedKey

namespace SumnerSignedRoster
open SumnerUnrooted

variable {V : Type*} [Finite V]

theorem canonicalTerm_mem_roster (T : OrientedTree V) (p : V) :
    normalize (chosenTerm T p) ∈ rootedRoster (Nat.card V) := by
  obtain ⟨iso⟩ := normalize_iso (chosenTerm T p)
  let E := iso.vertices.trans (chosenModel T p).vertices.symm
  have h : order (normalize (chosenTerm T p)) = Nat.card V :=
    (vertex_card_eq_order _).symm.trans (Nat.card_congr E)
  exact (rootedRoster_exact _ _).mpr ⟨h,normalize_idempotent _⟩

/-- A literal packed invariant of every actual finite rooted oriented tree
is included in the mathematically verified finite enumeration. -/
theorem actual_rootKey_mem (T : OrientedTree V) (p : V) :
    rootKey T p ∈ rootedKeyRoster (Nat.card V) :=
  Finset.mem_image.mpr ⟨_,canonicalTerm_mem_roster T p,rfl⟩

theorem rootedRoster_iso_unique {n : Nat} {t u : Forest} (ht : t ∈ rootedRoster n)
    (hu : u ∈ rootedRoster n) (e : RootIso t u) : t = u := by
  have h := isomorphism_normalized_eq e
  rwa [(rootedRoster_exact _ _).mp ht |>.2, (rootedRoster_exact _ _).mp hu |>.2] at h

/-- Each actual finite rooted oriented tree has exactly one representative
in the tree roster, up to the literal equality of canonical grammar syntax. -/
theorem actual_rooted_unique_rep (T : OrientedTree V) (p : V) :
    ∃! t, t ∈ rootedRoster (Nat.card V) ∧
      ∃ R : Realizes T.arcs t, R.vertices p = root t := by
  let t := normalize (chosenTerm T p)
  let A := chosenModel T p
  have ht : t ∈ rootedRoster (Nat.card V) := canonicalTerm_mem_roster T p
  obtain ⟨iso⟩ := normalize_iso (chosenTerm T p)
  let a : Realizes T.arcs t :=
    ⟨A.vertices.trans iso.vertices.symm, fun x y => (A.arc_iff _ _).trans
      (by simpa using (iso.arc_iff (iso.vertices.symm (A.vertices x))
        (iso.vertices.symm (A.vertices y))).symm)⟩
  have hr : a.vertices p = root t := by
    change iso.vertices.symm (A.vertices p) = root t
    rw [chosenRoot T p, ← iso.at_root, Equiv.symm_apply_apply]
  refine ⟨t, ⟨ht,a,hr⟩, ?_⟩
  rintro u ⟨hu,B,hB⟩
  let R : RootIso u t :=
    ⟨B.vertices.symm.trans a.vertices, by
        change a.vertices (B.vertices.symm (root u)) = root t
        rw [← hB, Equiv.symm_apply_apply, hr],
      fun x y => by simpa using
        ((B.arc_iff (B.vertices.symm x) (B.vertices.symm y)).symm.trans
          (a.arc_iff (B.vertices.symm x) (B.vertices.symm y)))⟩
  exact rootedRoster_iso_unique hu ht R

#print axioms actual_rootKey_mem
#print axioms rootedRoster_iso_unique
#print axioms actual_rooted_unique_rep
end SumnerSignedRoster
