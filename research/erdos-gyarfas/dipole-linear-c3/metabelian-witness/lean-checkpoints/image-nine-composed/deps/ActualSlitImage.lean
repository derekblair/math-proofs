import SignedSlitRows

namespace ActualSlitImage
open SignedSlitRows
variable {M : Type} [AddCommGroup M]

def imageEquiv (T : M ≃+ M) : image T ≃+ image T where
  toFun u := ⟨T u.val, map_image T u.property⟩
  invFun u := ⟨T.symm u.val, inv_image T u.property⟩
  left_inv u := Subtype.ext (T.symm_apply_apply u.val)
  right_inv u := Subtype.ext (T.apply_symm_apply u.val)
  map_add' u v := Subtype.ext (T.map_add u.val v.val)

/-- The genuine image chart, with no transition or displacement axioms supplied. -/
def actualChart (T : M ≃+ M) (x a b : M) : Restricted T x a b (image T) where
  inc := (image T).subtype
  e := imageEquiv T
  intertwine _ := rfl
  start := ⟨displacement T x, displacement_mem T x⟩
  left := ⟨displacement T a, displacement_mem T a⟩
  right := ⟨displacement T b, displacement_mem T b⟩
  start_spec := rfl
  left_spec := rfl
  right_spec := rfl

theorem initial_onto (T : M ≃+ M) (a b : M) :
    Function.Surjective (fun x => (actualChart T x a b).start) := by
  intro y
  obtain ⟨x, hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

/-- The same chart in any chosen additive coordinates. -/
def transport {T : M ≃+ M} {x a b : M} {J K : Type} [AddCommGroup J]
    [AddCommGroup K] (R : Restricted T x a b J) (φ : J ≃+ K) :
    Restricted T x a b K where
  inc := R.inc.comp φ.symm.toAddMonoidHom
  e := φ.symm.trans (R.e.trans φ)
  intertwine z := by simpa using R.intertwine (φ.symm z)
  start := φ R.start
  left := φ R.left
  right := φ R.right
  start_spec := by simpa using R.start_spec
  left_spec := by simpa using R.left_spec
  right_spec := by simpa using R.right_spec

#print axioms actualChart
#print axioms initial_onto
#print axioms transport
end ActualSlitImage
