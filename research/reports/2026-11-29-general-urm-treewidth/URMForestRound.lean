import URMForestCommand

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Feed the generated enables and words straight to the update
circuit. There is no test for termination in this data path. -/
def compressionRound (a : Bus v) (s : Fin m → Bus (d+1)) (z : Frame v m d) :
    Output (Frame v m d) :=
  let c := nextCommand z a s
  let r := editFrame z c.value.1 c.value.2
  ⟨r.value,c.gates+r.gates⟩

theorem compressionRound_gates (a : Bus v) (s : Fin m → Bus (d+1)) (z : Frame v m d) :
    (compressionRound a s z).gates = commandPrice v m d + editPrice v m d := by
  simp only [compressionRound,nextCommand_gates,editFrame_gates]

theorem compressionRound_stop (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (s : Fin m → Bus (d+1))
    (done : ¬ (URMForestLift.Reduction.candidates t T).Nonempty) :
    (compressionRound (maskBits T) s (frameOf d t)).value = frameOf d t := by
  simp only [compressionRound,nextCommand,nextVertex_none hv hm t T done,nextEdge_idle]
  exact idle_value (frameOf d t)

theorem compressionRound_alone (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (s : Fin m → Bus (d+1)) (x : Fin v)
    (hc : (URMForestLift.Reduction.candidates t T).Nonempty)
    (hx : x = (URMForestLift.Reduction.candidates t T).min' hc)
    (h : ¬ (incident t x).Nonempty) :
    (compressionRound (maskBits T) s (frameOf d t)).value = frameOf d (isolate t x h) := by
  have vertex : (nextVertex (frameOf d t) (maskBits T)).value = nameCommand d (some x) := by
    rw [hx,nextVertex_some hv hm t T hc]
  simp only [compressionRound,nextCommand,vertex,nextEdge_alone hv t s x h]
  exact update_alone t hv x h

theorem compressionRound_step (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (w : Fin m → Weight) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (x y : Fin v) (i : Fin m) (hc : (URMForestLift.Reduction.candidates t T).Nonempty)
    (hx : x = (URMForestLift.Reduction.candidates t T).min' hc)
    (h : (incident t x).Nonempty) (pick : i = strongest t w x h)
    (hi : i ∈ t.edges) (pair : t.ends i = (x,y) ∨ t.ends i = (y,x)) :
    (compressionRound (maskBits T) (fun j => word d (w j)) (frameOf d t)).value =
      frameOf d (contract t i hi x y pair) := by
  have vertex : (nextVertex (frameOf d t) (maskBits T)).value = nameCommand d (some x) := by
    rw [hx,nextVertex_some hv hm t T hc]
  have edge : (nextEdge (frameOf d t) (fun j => word d (w j)) (nameCommand d (some x))).value =
      nameCommand d (some i) := by
    rw [pick,nextEdge_step hv t w hw x h]
  simp only [compressionRound,nextCommand,vertex,edge]
  exact update_step t hv hm x y i hi pair

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionRound_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionRound_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionRound_alone
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionRound_step
