import URMRun
import URMBridgeVerifier

namespace URMPortEncoding
open URMCliquePorts
variable {V : Type*} {G : V → V → Prop} {p : V → V} {X : Set V}

def restrictMate (p : V → V) (X : Set V) (closed : ∀ x ∈ X, p x ∈ X) (x : X) : X :=
  ⟨p x, closed _ x.property⟩

/-- Extend a competing matching by the original mate off the closed set. -/
theorem UniqueMate.restrict (h : UniqueMate G p) (closed : ∀ x ∈ X, p x ∈ X) :
    UniqueMate (fun x y : X => G x y) (restrictMate p X closed) := by
  classical
  refine ⟨⟨fun x => Subtype.ext (h.1.inv x.val),
    fun x e => h.1.ne x.val (congrArg Subtype.val e), fun x => h.1.edge x.val⟩, ?_⟩
  intro q hq
  let r := fun x => if hx : x ∈ X then (q ⟨x,hx⟩).val else p x
  have inside (x : X) : r x = (q x).val := by simp [r, x.property]
  have outsideX (x : V) (hx : x ∉ X) : r x = p x := by simp [r, hx]
  have m : IsMatching G r := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · change r (r (⟨x,hx⟩ : X).val) = _
        rw [inside, inside, hq.inv]
      · have ho : p x ∉ X := fun e => hx (h.1.inv x ▸ closed _ e)
        rw [outsideX x hx, outsideX _ ho, h.1.inv]
    · intro x e
      by_cases hx : x ∈ X
      · exact hq.ne ⟨x,hx⟩ (Subtype.ext ((inside ⟨x,hx⟩).symm.trans e))
      · exact h.1.ne x ((outsideX x hx).symm.trans e)
    · intro x
      by_cases hx : x ∈ X
      · rw [show r x = _ from inside ⟨x,hx⟩]
        exact hq.edge ⟨x,hx⟩
      · rw [outsideX x hx]
        exact h.1.edge x
  funext x
  exact Subtype.ext ((inside x).symm.trans (congrFun (h.2 r m) x))

def Bridges (G : V → V → Prop) (p : V → V) :=
  ∀ X : Set V, X.Nonempty → (∀ x ∈ X, p x ∈ X) →
    ∃ Y : Set V, Y ⊆ X ∧ ∃ u ∈ Y, p u ∉ Y ∧
      ∀ x ∈ Y, ∀ y ∉ Y, y ∈ X → G x y → x = u ∧ y = p u

theorem unique_of_bridges [Fintype V] [DecidableEq V] (hp : IsMatching G p)
    (test : Bridges G p) : UniqueMate G p :=
  ⟨hp, fun _ hq => (URMBridgeVerifier.hereditary_sound hp.inv hq.inv hp.ne hq.ne
    hp.edge hq.edge test).symm⟩

end URMPortEncoding
