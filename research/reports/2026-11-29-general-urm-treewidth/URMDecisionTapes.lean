import URMDecisionTags
import URMHeaderTapesLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Forest.Stream
open Spool.Direct

def tapeWalk (t B q m : ℕ) (x : Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Header.tapeLink t B q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*z.2.1,r.2.2+(linkedFees z.1+z.2.2))

theorem tape_eq (t B q m : ℕ) (xs f h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    let x := Header.pack t q xs f
    tagWalk t B q m x h u g bs k a =
      (tapeWalk t B q m x h u g bs k a).map
        (fun z => (z.1,z.2.1,z.2.2+Header.tapeSaving q)) := by
  dsimp only [tagWalk,tapeWalk]
  rw [Header.tapeLink_eq]
  cases Header.tapeLink t B q m (Header.pack t q xs f) h u g <;>
    simp only [Option.map,add_assoc]

theorem tape_halt (t B q m : ℕ) (xs f h u g bs : List Bool) (k : Bus (m+1)) (a : Request)
    (y : Account) (i p cap : ℕ)
    (ok : tagWalk t B q m (Header.pack t q xs f) h u g bs k a = some (.halt y,i,p))
    (bound : p+i ≤ cap) :
    ∃ z, tapeWalk t B q m (Header.pack t q xs f) h u g bs k a = some (.halt y,i,z) ∧
      z+Header.tapeSaving q = p ∧ z+i ≤ cap := by
  rw [tape_eq] at ok
  cases hrun : tapeWalk t B q m (Header.pack t q xs f) h u g bs k a with
  | none => simp [hrun] at ok
  | some r =>
    obtain ⟨x,j,z⟩ := r
    rw [hrun] at ok
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,price⟩ := ok
    exact ⟨z,rfl,price,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tapeWalk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tape_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tape_halt
