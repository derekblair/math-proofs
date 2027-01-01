import MathProofs.HasseJump.CountWindow
import MathProofs.HasseJump.CountTemplateCost

/-! # One evaluation for a list of requested scores

A packet stores the program once, with one list of flag bits and
addresses for each requested score. Evaluation fixes the prefix and
builds the memory before mapping over the requested outputs.
-/

namespace HasseJump.CountProgram.Window
open Guarded Sheets HasseTreedepth Param
open Binary (Word value)
open SignedDecisions (bit)
open PrefixRank (fiber)

abbrev Packet := ℕ × Mask × Program × List Flags

def outputs (n : ℕ) (p : Plan) (ok : Bool) (fs : List Flags) : List Word :=
  let k := 2*n+1
  let cells := memory k p
  fs.map fun f => line k cells (output n p (screen ok f))

def histogram (x : Packet) (bits : Word) : List Word :=
  outputs x.1 (strip bits x.2.2.1) (allows bits x.2.1) x.2.2.2

def column (x : Packet) (j : ℕ) : Template :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.getD j [])

def indexed (x : Packet) (j : ℕ) := Guarded.index (column x j)

theorem lengths (x : Packet) (bits : Word) :
    (histogram x bits).length = x.2.2.2.length ∧
      ∀ w ∈ histogram x bits, w.length = 2*x.1+1 := by
  refine ⟨by simp only [histogram,outputs,List.length_map],?_⟩
  intro w hw
  simp only [histogram,outputs] at hw
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
  exact line_length _ _ _

open scoped Classical
noncomputable section
variable (H : Finset ℤ) (P : Poset) (v : Weight (Fin P.code.N))

def packet (zs : List ℤ) : Packet :=
  (P.code.N,rootMask (Binary.pairs P.code.N) (coversB P.code.rel),
    (block H P v).1,zs.map (flags H P v))

theorem column_eq (zs : List ℤ) (j : ℕ) (hj : j < zs.length) :
    column (packet H P v zs) j = single H P v zs[j] := by
  have h : j < (zs.map (flags H P v)).length := by rwa [List.length_map]
  simp only [column,packet,getD_of_lt [] h,List.getElem_map,single]

/-- Output order and multiplicity follow the request, even outside H.
No length condition is needed because decisions zip with the pair list. -/
theorem histogram_eq (span : Spans v H) (zs : List ℤ) (bits : Word) :
    (histogram (packet H P v zs) bits).map value =
      zs.map fun z => (fiber bit (family P v z) (decisions P bits)).card := by
  simp only [histogram,packet,outputs,List.map_map,Function.comp_def]
  apply congrArg (fun f : ℤ → ℕ => zs.map f)
  funext z
  exact exact_bin H P v span z bits

def levels (n : ℕ) := (List.range (n+1)).map fun j : ℕ => (j : ℤ)

theorem cardinalities (bits : Word) :
    (histogram (packet (sizes P.code.N) P (fun _ => 1) (levels P.code.N)) bits).map value =
      (List.range (P.code.N+1)).map fun j =>
        (fiber bit (Finset.univ.filter fun S : Arcs (Fin P.code.N) =>
          Feasible (coversB P.code.rel) S ∧ cardRel S = j) (decisions P bits)).card := by
  have span : Spans (fun _ : Fin P.code.N × Fin P.code.N => 1) (sizes P.code.N) := by
    simpa only [Fintype.card_fin] using (sizes_span (V := Fin P.code.N))
  rw [histogram_eq _ _ _ span,levels,List.map_map]
  simp only [Function.comp_def,family,unit_score,Int.ofNat_inj]

/-- Signed output in increasing score order, with the zero score at
position M. The magnitude bound includes the whole input matrix. -/
def interval {V : Type} [Fintype V] (w : Weight V) :=
  let M := ∑ e : V × V, |w e|
  (List.range (2*M.toNat+1)).map fun j => (j : ℤ) - M

theorem interval_eq {V : Type} [Fintype V] (w : Weight V) :
    (interval w).toFinset = window w := by
  ext z
  simp [interval,Sheets.window]

theorem all_scores (bits : Word) :
    (histogram (packet (window v) P v (interval v)) bits).map value =
      (interval v).map fun z => (fiber bit (family P v z) (decisions P bits)).card :=
  histogram_eq _ _ _ (window_span v) _ _

end
end HasseJump.CountProgram.Window
