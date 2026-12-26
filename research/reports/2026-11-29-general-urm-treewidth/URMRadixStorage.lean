import URMRadixWork
import URMStorage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix
open URMChoice URMTreewidth

/-- A subtree can use the modulus chosen at the root. Only its exact
objective bound depends on its own introduced edges. Include raw
emissions and every suffix table, even before a better score arrives. -/
theorem temporary {V : Type} [DecidableEq V] {G : SimpleGraph V} {td : NiceTD V}
    {t : ℕ} (m : ℕ) (a : Input V) (h : td.SubtreeValid G t) (f : V → Fin (t+1))
    (B : ℕ) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (i : ℕ) (p : State (t+1) × Value (Word m)) :
    let ys := incoming (compile (base m : Word m) (schedule a td f))
    p ∈ ys ∨ p ∈ collect (ys.drop i) →
      p.2.1.natAbs < 2^(Nat.log 2 td.introEdges.card + 1 + B) ∧
      p.2.2.val < 2^((m+1)*(m+1)) := by
  intro ys hp
  let xs := incoming (compile (Polynomial.X : Poly) (schedule a td f))
  have raw : xs.map (changeRow (specialize m)) = ys := by
    unfold xs ys
    rw [change_incoming,at_X]
  have part : (collect (xs.drop i)).map (changeRow (specialize m)) =
      collect (ys.drop i) := by
    rw [change_collect,List.map_drop,raw]
  refine ⟨?_,word_bound m _⟩
  rcases hp with hp|hp
  · rw [← raw] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (Storage.temporary a h f B hw i q (.inl hq)).1
  · rw [← part] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (Storage.temporary a h f B hw i q (.inr hq)).1

end URMForestLift.Reduction.Summary.Bits.Program.Radix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.temporary
