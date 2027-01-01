import MathProofs.DyadicRank.StoredRetainedTrace
import MathProofs.DyadicRank.Formula

/-! One shared zero initializes every scratch register. Input ports
may be assigned arbitrary field values and arbitrary directions. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift StoredBody Tape.Formula
variable {I : Type} {m k q r : ℕ}

def initialName (k r : ℕ) (port : I → ℕ) : File I k → ℕ :=
  Sum.elim (fun i => address (port i)) (fun _ => address r+4)

theorem start_match (e : File I k ≃ Fin m) (port : I → ℕ) (hp : ∀ i, port i < r)
    (v d : ℕ → ZMod q) (hd : ∀ j, address r ≤ j → d j = 0) :
    Match e r v d (initial k (fun i => dual (signal v d (address (port i)))))
      (startFile q r e (initialName k r port)) := by
  have h := ports_spec v r
  let u : Cmd (ZMod q) := .leaf 4 0
  have hu : dst u (cursor (ports v r)) = address r+4 := by rw [h.1]; rfl
  have hw (i : I) : atSlot d (ports v r) (address (port i)) =
      dual (signal v d (address (port i))) := by
    obtain ⟨hl,hv⟩ := ports_read v (hp i)
    rw [atSlot,hv,flow_leaf d (h.2.2.2 ▸ hl : address (port i) ∈ leaves (ports v r))]
    unfold signal dual
    rw [show (address (port i)-1)/2 = port i by unfold address; omega]
  constructor
  · simp [startFile]
  · change cursor (u :: ports v r) = address r+6
    rw [cursor,hu]
  · exact Nat.le_add_right ..
  · exact h.2.2.1
  · exact ⟨trivial,le_rfl⟩
  · intro i
    rw [start_addr]
    change initialName k r port i ∈ live (u :: ports v r)
    rw [live,Finset.mem_insert,hu]
    cases i with
    | inl i => exact Or.inr (ports_read v (hp i)).1
    | inr i => exact Or.inl rfl
  · intro i
    rw [start_addr]
    cases i with
    | inl i => exact (prior (ports_read v (hp i)).1 u).trans (hw i)
    | inr i =>
      change atSlot d (u :: ports v r) (address r+4) = 0
      apply TrivSqZeroExt.ext <;>
        simp [atSlot,values,flow,u,dst,h.1,eval,hd _ (Nat.le_add_right (address r) 4)]

end DyadicRank.StoredRetained.Lower
