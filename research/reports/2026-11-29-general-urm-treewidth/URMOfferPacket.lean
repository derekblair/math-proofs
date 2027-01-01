import URMOfferRoute
import URMCodePacket
import URMRibbonExact

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
open Routing (raw spanBits)
open Sequential.Serial.Ribbon (vector_lossless)

def flat {h d : ℕ} (z : Fin h → Bus d) := (List.ofFn z).flatMap List.ofFn

/-- On the pump's actual fetch, the packet already contains the
input to the router. This also holds on padded short inputs. -/
theorem flat_packet (h d : ℕ) (s : List Bool) :
    flat (takeWords h d s).value = (takeWords h d s).bits := by
  rw [flat,payload_frames]
  exact congrArg List.ofFn (vector_lossless (p := raw d) (fun _ => rfl) h
    (Sequential.pull (spanBits d h) s).value)

theorem flat_strip {b q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (d : ℕ) (c : Code (Pins a E)) :
    flat (fields a f d c) = payload (encodeStrip d (layout a f) c) := by
  rw [flat,payload_frames,payload_eq] <;> rfl

/-- Only a proof splits the word array. Runtime routing sees the
single, unseparated tape of the packet. -/
theorem packet_eq {b skip m j h d : ℕ} (z : Fin h → Bus d)
    (a e x y : List (Bus d)) (ha : a.length = b) (he : e.length = skip)
    (hx : x.length = m) (hy : y.length = j)
    (hz : List.ofFn z = a ++ (e ++ (x ++ y))) :
    route b skip m j d (flat z) =
      ⟨(List.ofFn z).map List.ofFn,(a ++ x).map List.ofFn,
        (a ++ y).map List.ofFn,[],fee h d⟩ := by
  have len := congrArg List.length hz
  simp only [List.length_ofFn,List.length_append,ha,he,hx,hy] at len
  have eq := route_eq a e x y []
  rw [ha,he,hx,hy,show b+skip+m+j = h by omega] at eq
  simp only [flat,hz,List.flatMap_append,List.append_nil] at eq ⊢
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.flat_packet
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.flat_strip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.packet_eq
