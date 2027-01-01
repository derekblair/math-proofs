import URMPostorderEnvelope

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice URMTreewidth
variable {V : Type} [DecidableEq V] {t : ℕ}

def controls {b d w : ℕ} (L : Library b d w) (s : Tree b) :=
  (expandCode L (commands w s)).map Prod.fst

/-- Routing treats the two mode bits at each node as fixed. Varying
weights and both masks preserves the complete sequence of these bits. -/
theorem controls_fixed (e : Book (t+1)) (d w : ℕ) (td : NiceTD V)
    (a a' : Input V) (f : V → Fin (t+1)) :
    level (schedule a td f) = level (schedule a' td f) ∧
    controls (library e d w) (schedule a td f) =
      controls (library e d w) (schedule a' td f) := by
  unfold controls expandCode
  induction td generalizing f with
  | leaf => exact ⟨rfl,rfl⟩
  | introV v c ih =>
    simp only [schedule,level,commands,List.map_append,(ih f).1,(ih f).2,and_self]
  | forgetV v c ih =>
    simp only [schedule,level,commands,List.map_append,(ih _).1,(ih _).2,and_self]
  | introE u v c ih =>
    simp only [schedule,level,commands,List.map_append,List.map_singleton,weighted,
      (ih f).1,(ih f).2,image,bank,and_self]
  | join l r hl hr =>
    simp only [schedule,level,commands,(hl f).1,(hr f).1,true_and]
    split <;> simp only [List.map_append,(hl f).2,(hr f).2]

/-- A single statement of the scope of the advised evaluator. Both
resources include dispatch. Space includes the entire input. Costs
do not cover generating the advice, command tape or control wiring. -/
theorem scheduled_budget (t d m B : ℕ) :
    let b := t+1
    let w := Nat.log 2 m + 1 + B
    ∃ (L : Library b d w) (k : Address b),
    ∀ (td : NiceTD V) (G : SimpleGraph V) (a : Input V),
      td.RootValid G t → td.nodeCount = d → td.introEdges.card = m →
      (∀ i ∈ td.introEdges, (a.weight i).natAbs ≤ 2^B) →
      let s := instructions a t td
      let xs := commands w s
      let r := drive L k xs []
      xs.length = d ∧
      r.answer.map observe = (solve (Polynomial.X : Poly) s).map exactValue ∧
      r.traffic = 2*d*cmdBits b w + 4*d*Frame b d w ∧
      r.gates + r.traffic + (resident b d w + r.peak) ≤
        2^((attemptBits b + 4)*40) * (d+w+2)^40 := by
  intro b w
  obtain ⟨L,k,h⟩ := scheduled_shared (V := V) t d m B
  refine ⟨L,k,?_⟩
  intro td G a valid nodes edges hw s xs r
  obtain ⟨len,ans,_,time,cost,space⟩ := h td G a valid nodes edges hw
  refine ⟨len,ans,time.trans ?_,(Nat.add_le_add cost space).trans (resources_le _ _ _)⟩
  rw [← mul_assoc,mul_comm d 2]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.controls_fixed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.scheduled_budget
