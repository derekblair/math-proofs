import HasseUnitPackets
import HasseDivisionProbes
import HassePacketLookup
import HasseStreamWindows
import HasseWidthAcceptance

/-! The unsigned pass runs on the actual register routine. Separately,
a strict check from a paired checkpoint certifies every intervening
edge and both endpoints without consuming the packets a second time. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
open HasseVertexCoverFPT Replay.Batch Replay.Columns Routines
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- The register computation does not require a successful packet
check. The operands and quotient are padded little-endian ones. -/
theorem routine (w : ℕ) (h : 3 ≤ w) (sx sy : Bool) :
    let y := bits (w+1) 1
    let z := bits (w+1) 0
    Follows divPass.prog (some (.inl (.run sx sy .start))) (Routines.alu [] y z y.reverse [] [] [])
      (some (.inl (.dropR sx sy))) (Routines.alu [] y z [] [] [] y)
      ((packets w).flatMap Packet.words) := by
  let y := bits (w+1) 1
  let z := bits (w+1) 0
  have vy : value y = 1 := by
    change value (true :: bits w 0) = 1
    simp [value,HasseCounting.Stack.bit,value_bits]
  have vz : value z = 0 := by simp [z,value_bits]
  have len : z.length = y.length := by simp [z,y,bits_length]
  have lt : value z < value y := by rw [vz,vy]; decide
  have fit : 2*value y ≤ 2^y.length := by
    rw [vy,show y.length = w+1 from bits_length _ _,pow_succ]
    have : 0 < 2^w := by positivity
    omega
  have path := div_words (fun _ => []) divPass.prog _ _ _ _ _ _ (Routines.linked sx sy)
    y.reverse y z [] len lt fit
  obtain ⟨ql,rl,less,total⟩ := Div.divide_spec y.reverse y z [] len lt fit
  let ans := Div.divide y.reverse y z []
  have rv : value ans.2 = 0 := Nat.eq_zero_of_le_zero (by rw [vy] at less; exact Nat.le_of_lt_succ less)
  have qv : value ans.1 = 1 := by
    change value y.reverse.reverse + 2^y.reverse.length * (value z + value [] * value y) =
      value ans.2 + value ans.1 * value y at total
    simpa [List.reverse_reverse,vy,vz,value,rv] using total.symm
  have r : ans.2 = z := word_ext (rl.trans len.symm) (rv.trans vz.symm)
  have q : ans.1 = y := word_ext (by simpa only [List.length_nil,List.length_reverse,
    Nat.zero_add] using ql) (qv.trans vy.symm)
  change Follows _ _ (Routines.alu [] y z y.reverse [] [] []) _ (Routines.alu [] y ans.2 [] [] [] ans.1)
    (divWords y.reverse y z) at path
  rw [q,r] at path
  dsimp only
  rw [exact_words w h]
  exact path

variable {I : Input} {s u : Active} {w : ℕ}

def check (w : ℕ) (s : Active) :=
  (packets w).foldl (acceptPacket pairedCode pairedMatch) (some s)

theorem live (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u) :
    u.acc.steps = s.acc.steps + Div.ticks (w+1) (w+1) ∧
    ∀ j < Div.ticks (w+1) (w+1), ∃ x,
      lookupPackets pairedCode pairedMatch s (packets w) j = some x ∧
      CompiledAt I (s.acc.steps+j) x ∧
      (DivisionGaps.localWords (w+1))[j]? = some x.code ∧
      (allCodes I)[s.acc.steps+j]? = some x.code := by
  unfold check at pass
  obtain ⟨valid,split⟩ := entry.retry_sound (strict_retry pass)
  have size := congrArg List.length split
  simp only [unread,List.length_map,List.length_drop,List.length_append,duration w h] at size
  have before := entry.le
  have after := valid.le
  refine ⟨by omega,?_⟩
  intro j lt
  have fits := lt_of_lt_of_eq lt (duration w h).symm
  obtain ⟨x,found,step,word⟩ := packet_lookup entry pass j fits
  refine ⟨x,found,step,by rw [← exact_words w h,word],?_⟩
  obtain ⟨_,_,_,_,codes⟩ := packet_slice entry pass
  rw [← List.getElem?_drop,codes,List.getElem?_append_left fits,word]

theorem individual (h : 3 ≤ w) (entry : Aligned I s) (pass : check w s = some u) (a b : ℕ) :
    Tandem.checkInterval I a b
      (fun i => (WidthPackets.readWord (packets w) (i-s.acc.steps)).getD 0)
      (s.acc.steps,u.acc.steps) = true := by
  obtain ⟨time,atStep⟩ := live h entry pass
  rw [Tandem.check_interval]
  intro i lo hi
  obtain ⟨x,_,_,word,code⟩ := atStep (i-s.acc.steps) (by omega)
  rw [Nat.add_sub_of_le lo] at code
  rewrite [WidthPackets.readWord_eq,exact_words w h,word,code]; rfl

open DivisionGaps DivisionGaps.Probes in
/-- A single check at dispatch suffices for all four probe interiors
of that sample. There is no separate acceptance premise at a probe. -/
theorem probes (p : ℕ) (bound : p < 196) (aligned : Aligned I s)
    (clock : s.acc.steps = DivisionGaps.Probes.start p) (pass : check pad s = some u) (a b : ℕ) :
    Tandem.checkInterval I a b (fun _ => 793) (lo p,hi p) = true := by
  have hp : 3 ≤ pad := by decide
  have size : (localWords DivisionGaps.width).length = Div.ticks (pad+1) (pad+1) := by
    rw [DivisionGaps.width,← exact_words pad hp,duration pad hp]
  obtain ⟨_,_,_,_,_,_,base⟩ := Probes.address p bound
  have early : DivisionGaps.Probes.start p ≤ lo p := by rw [base]; exact Nat.le_add_right _ _
  rw [Tandem.check_interval]
  intro i l r
  have hit := prediction p (i-lo p) bound (by omega)
  rw [Nat.add_sub_of_le l] at hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [size] at lt
  obtain ⟨x,_,_,word,code⟩ := (live hp aligned pass).2 _ lt
  have same := Option.some.inj (word.symm.trans hit)
  rwa [clock,Nat.add_sub_of_le (early.trans l),same] at code

end HasseCounting.Stack.SampleSweep.Segment.Witness.UnitPackets
