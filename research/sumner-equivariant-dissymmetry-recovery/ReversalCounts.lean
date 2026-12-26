import ActualRootedRoster
import SyntaxTree

namespace SumnerSignedRoster
open SumnerUnrooted

def signedMass (b : Bool) : Forest → Nat
  | .nil => 0
  | .cons s c d => (if s = b then order c else 0) + signedMass b d

theorem signedMass_eq_sum (b : Bool) (t : Forest) :
    signedMass b t = ((branches t).map (fun c => if c.1 = b then order c.2 else 0)).sum := by
  induction t with
  | nil => rfl
  | cons s c d _ ih => simp [signedMass, branches, ih]

theorem order_eq_signedMass (t : Forest) : order t = 1 + signedMass false t + signedMass true t := by
  induction t with
  | nil => rfl
  | cons s c d _ ih =>
    change links d + 1 = _ at ih
    cases s <;> simp [order, links, signedMass] <;> omega

theorem norm_order (t : Forest) : order (normalize t) = order t := by
  obtain ⟨R⟩ := normalize_iso t
  simpa only [vertex_card_eq_order] using Nat.card_congr R.vertices

theorem signedMass_normalize (b : Bool) (t : Forest) :
    signedMass b (normalize t) = signedMass b t := by
  simp only [signedMass_eq_sum, normalize_branches]
  rw [((sortChildren_perm ((branches t).map normChild)).map
    (fun c => if c.1 = b then order c.2 else 0)).sum_eq]
  simp [List.map_map, Function.comp_def, normChild, norm_order]

theorem signedMass_flip (b : Bool) (t : Forest) :
    signedMass b (flip t) = signedMass (!b) t := by
  induction t with
  | nil => rfl
  | cons s c d _ ih =>
    cases s <;> cases b <;> simp [flip, signedMass, ih, flip_preserves_order]

theorem flip_flip (t : Forest) : flip (flip t) = t := by
  induction t with
  | nil => rfl
  | cons s c d hc hd => simp [flip,hc,hd]

theorem normalizedFlip_preserves_order (t : Forest) : order (normalize (flip t)) = order t :=
  (norm_order _).trans (flip_preserves_order _)

def flip_isom {t u : Forest} (R : RootIso t u) : RootIso (flip t) (flip u) where
  vertices := (flipVertices t).symm.trans (R.vertices.trans (flipVertices u))
  at_root := by
    rw [← flip_root t, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
      R.at_root, flip_root]
  arc_iff := by
    intro x y
    have h := flip_arc t ((flipVertices t).symm x) ((flipVertices t).symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.trans ((R.arc_iff _ _).trans (flip_arc u _ _).symm)

theorem normalizedFlip_twice (t : Forest) :
    normalize (flip (normalize (flip t))) = normalize t := by
  obtain ⟨R⟩ := normalize_iso (flip t)
  simpa only [flip_flip] using isomorphism_normalized_eq (flip_isom R)

theorem rooted_fixed_flip_order_odd {t : Forest} (fixed : normalize (flip t) = normalize t) :
    ∃ k, order t = 2 * k + 1 := by
  have hm := congrArg (signedMass false) fixed
  simp only [signedMass_normalize, signedMass_flip] at hm
  change signedMass true t = signedMass false t at hm
  exact ⟨signedMass true t, by rw [order_eq_signedMass, ← hm]; omega⟩

/-- A genuinely root-preserving reversal of an actual oriented tree has
odd order. No census or arithmetic generating function is used. -/
theorem actual_root_reversal_order_odd {V : Type*} [Finite V] (T : OrientedTree V) (p : V)
    (e : DirIso T.arcs (Reverse T.arcs)) (fixes : e.e p = p) :
    ∃ k, Nat.card V = 2 * k + 1 := by
  let t := chosenTerm T p
  let A := chosenModel T p
  let f := A.vertices.symm.trans (e.e.trans (A.vertices.trans (flipVertices t)))
  have atRoot : f (root t) = root (flip t) := by
    change flipVertices t (A.vertices (e.e (A.vertices.symm (root t)))) = root (flip t)
    rw [← chosenRoot T p, Equiv.symm_apply_apply, fixes, chosenRoot T p, flip_root]
  have arcs x y : Arc t x y ↔ Arc (flip t) (f x) (f y) := by
    have hA := A.arc_iff (A.vertices.symm x) (A.vertices.symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hA
    exact hA.symm.trans ((e.arc_iff _ _).trans ((A.arc_iff _ _).trans (flip_arc t _ _).symm))
  let R : RootIso t (flip t) := ⟨f,atRoot,arcs⟩
  obtain ⟨k,hk⟩ := rooted_fixed_flip_order_odd (isomorphism_normalized_eq R).symm
  exact ⟨k,(Nat.card_congr A.vertices).trans ((vertex_card_eq_order t).trans hk)⟩

/-- Keeping the externally oriented dart fixed while reversing actual arcs
is impossible. This is the zero fixed term in the equivariant count. -/
theorem no_reversal_fixed_dart {V : Type*} (T : OrientedTree V) {x y : V}
    (adj : T.graph.Adj x y) (e : DirIso T.arcs (Reverse T.arcs))
    (hx : e.e x = x) (hy : e.e y = y) : False := by
  have hb := e.arc_iff x y
  rw [hx,hy] at hb
  rcases T.cover adj with h | h
  · exact T.antisym h (hb.mp h)
  · exact T.antisym h (hb.mpr h)

#print axioms actual_root_reversal_order_odd
#print axioms no_reversal_fixed_dart
end SumnerSignedRoster
