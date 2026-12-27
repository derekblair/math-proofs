import URMForestCandidate
import URMForestStrongest

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Recompute incidence at the selected word. Mask with its enable
so that an idle round cannot accidentally contract at vertex zero. -/
def selectedHits (z : Frame v m d) (x : Bool × Bus d) : Output (Bus m) :=
  let h := touches z x.2
  ⟨fun i => x.1 && (h i).value,∑ i, ((h i).gates+1)⟩

theorem selectedHits_gates (z : Frame v m d) (x : Bool × Bus d) :
    (selectedHits z x).gates = m*(touchPrice d+1) := by
  simp only [selectedHits,touches_gates,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

theorem selectedHits_iff (hv : v < 2^d) (t : SmallTree v m) (x : Fin v) (i : Fin m) :
    (selectedHits (frameOf d t) (nameCommand d (some x))).value i = true ↔
      i ∈ incident t x := by
  simp only [selectedHits,nameCommand,Bool.true_and,touches_iff hv]

def nextEdge (z : Frame v m d) (s : Fin m → Bus (d+1)) (x : Bool × Bus d) :
    Output (Bool × Bus d) :=
  let a := selectedHits z x
  let i := strongestName a.value s
  ⟨i.value,a.gates+i.gates⟩

def edgeNamePrice (m d : ℕ) := m*(touchPrice d+1) + strongestPrice m d

theorem nextEdge_gates (z : Frame v m d) (s : Fin m → Bus (d+1)) (x : Bool × Bus d) :
    (nextEdge z s x).gates = edgeNamePrice m d := by
  simp only [nextEdge,selectedHits_gates,strongestName_gates,edgeNamePrice]

theorem nextEdge_idle (z : Frame v m d) (s : Fin m → Bus (d+1)) :
    (nextEdge z s (nameCommand d (none : Option (Fin v)))).value =
      nameCommand d (none : Option (Fin m)) := by
  refine strongestName_none (selectedHits z (nameCommand d (none : Option (Fin v)))).value s ?_
  intro i
  simp [selectedHits,nameCommand]

theorem nextEdge_alone (hv : v < 2^d) (t : SmallTree v m) (s : Fin m → Bus (d+1))
    (x : Fin v) (h : ¬ (incident t x).Nonempty) :
    (nextEdge (frameOf d t) s (nameCommand d (some x))).value =
      nameCommand d (none : Option (Fin m)) := by
  refine strongestName_none (selectedHits (frameOf d t) (nameCommand d (some x))).value s ?_
  exact fun i hi => h ⟨i,(selectedHits_iff hv t x i).mp hi⟩

theorem nextEdge_step (hv : v < 2^d) (t : SmallTree v m) (w : Fin m → Weight)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (x : Fin v) (h : (incident t x).Nonempty) :
    (nextEdge (frameOf d t) (fun i => word d (w i)) (nameCommand d (some x))).value =
      nameCommand d (some (strongest t w x h)) := by
  obtain ⟨yes,top⟩ := strongest_spec t w x h
  exact strongestName_some (selectedHits (frameOf d t) (nameCommand d (some x))).value
    w hw (strongest t w x h) ((selectedHits_iff hv t x _).mpr yes)
    (fun i hi => top i ((selectedHits_iff hv t x i).mp hi))

/-- Both names are generated before either mask or any port changes. -/
def nextCommand (z : Frame v m d) (a : Bus v) (s : Fin m → Bus (d+1)) :
    Output ((Bool × Bus d) × (Bool × Bus d)) :=
  let x := nextVertex z a
  let i := nextEdge z s x.value
  ⟨(x.value,i.value),x.gates+i.gates⟩

def commandPrice (v m d : ℕ) := vertexPrice v m d + edgeNamePrice m d

theorem nextCommand_gates (z : Frame v m d) (a : Bus v) (s : Fin m → Bus (d+1)) :
    (nextCommand z a s).gates = commandPrice v m d := by
  simp only [nextCommand,nextVertex_gates,nextEdge_gates,commandPrice]

theorem nextCommand_stop (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (s : Fin m → Bus (d+1))
    (done : ¬ (URMForestLift.Reduction.candidates t T).Nonempty) :
    (nextCommand (frameOf d t) (maskBits T) s).value =
      (nameCommand d (none : Option (Fin v)),nameCommand d (none : Option (Fin m))) := by
  simp only [nextCommand,nextVertex_none hv hm t T done,nextEdge_idle]

theorem nextCommand_alone (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (s : Fin m → Bus (d+1)) (x : Fin v)
    (hc : (URMForestLift.Reduction.candidates t T).Nonempty)
    (hx : x = (URMForestLift.Reduction.candidates t T).min' hc)
    (h : ¬ (incident t x).Nonempty) :
    (nextCommand (frameOf d t) (maskBits T) s).value =
      (nameCommand d (some x),nameCommand d (none : Option (Fin m))) := by
  have vertex : (nextVertex (frameOf d t) (maskBits T)).value = nameCommand d (some x) := by
    rw [hx,nextVertex_some hv hm t T hc]
  simp only [nextCommand,vertex,nextEdge_alone hv t s x h]

theorem nextCommand_step (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (w : Fin m → Weight) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (x : Fin v) (i : Fin m) (hc : (URMForestLift.Reduction.candidates t T).Nonempty)
    (hx : x = (URMForestLift.Reduction.candidates t T).min' hc)
    (h : (incident t x).Nonempty) (pick : i = strongest t w x h) :
    (nextCommand (frameOf d t) (maskBits T) (fun j => word d (w j))).value =
      (nameCommand d (some x),nameCommand d (some i)) := by
  have vertex : (nextVertex (frameOf d t) (maskBits T)).value = nameCommand d (some x) := by
    rw [hx,nextVertex_some hv hm t T hc]
  have edge : (nextEdge (frameOf d t) (fun j => word d (w j)) (nameCommand d (some x))).value =
      nameCommand d (some i) := by
    rw [pick,nextEdge_step hv t w hw x h]
  simp only [nextCommand,vertex,edge]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.selectedHits_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.selectedHits_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextEdge_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextEdge_idle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextEdge_alone
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextEdge_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextCommand_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextCommand_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextCommand_alone
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextCommand_step
