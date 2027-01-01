import HasseFlow
import HasseWords

/-! Charge a complete run before converting from labels to input bits.
The copy and trim loops together process the entire returned word once.
The last transition checks the empty value stack and halts. -/
namespace HasseVertexCoverFPT

/-- Conversion at the actual length, including the one-bit empty input. -/
theorem labels_eight_raw (I : Input) :
    (I.n+1)^8 ≤ 4 * (encodeInput I).length^4 := by
  rw [input_length]
  ring_nf
  omega

/-- The original target allows one extra bit in the size measure. -/
theorem labels_eight_input (I : Input) :
    (I.n+1)^8 ≤ 2 * ((encodeInput I).length+1)^4 := by
  rw [input_length]
  ring_nf
  omega

end HasseVertexCoverFPT

namespace HasseCounting.Stack
open HasseVertexCoverFPT Turing

variable {K L : Type} [DecidableEq K]

/-- The wrapper costs exactly the header length plus the returned word
length plus one. Padding does not introduce a second output pass. -/
theorem Flow.wrap_word (F : Flow (Port K)) (e : F.Lbl)
    (he : F.entry Label.body Label.trim = Label.body e)
    (I : Input) {w : List Bool} {steps : ℕ}
    (run : Runs F (start I) (slots [] [] w.reverse []) steps)
    (hv : value w = count I) :
    Trace (framed e F.body) (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (count I))) (steps + (I.n+1) + (w.length+1)) := by
  have tr := F.framed_trace e he run
  obtain ⟨pad, hw⟩ := pad_word w
  rw [hv] at hw
  rw [hw, List.reverse_append, List.reverse_replicate] at tr
  have len := congrArg List.length hw
  rw [List.length_append, List.length_replicate] at len
  rw [show steps + (I.n+1) + (w.length+1) =
    (encodeCount (count I)).length+1+pad+(steps+(I.n+1)) by omega]
  exact wrap e F.body I pad steps tr

/-- Transfer the very same terminating trace to any larger TM2 budget. -/
theorem Trace.outputs [Fintype K] [Fintype L] {e : L} {p : Body K L}
    {input output : List Bool} {steps budget : ℕ}
    (tr : Trace (framed e p) (some .header) (slots input [] [] [])
      none (slots [] [] [] output) steps) (bound : steps ≤ budget) :
    Nonempty (TM2OutputsInTime (device e p).tm input (some output) budget) := by
  refine ⟨⟨⟨_, ?_⟩, bound⟩⟩
  erw [Option.map_some, init_eq e p, halt_eq e p]
  exact tr.steps

end HasseCounting.Stack
