import URMRosterTree
import URMFeedPass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Memory
open Linker.Producer

/-- A callback receives the full word from a deposited key.
Its accumulator records actual setup and transfer work. -/
def serve (a x : Head) : Head × ℕ :=
  let k := dimensions a
  let r := loadRow k.slots k.digit x
  (r.word,k.work+r.work)

def servePair (a x y : Head) : (Bool × Head × Head) × ℕ :=
  let k := dimensions a
  let z := Emit.Feed.inspect k.slots x y
  let l := loadRow z.width k.digit z.left
  let r := loadRow z.width k.digit z.right
  ((z.reply.ok,l.word,r.word),k.work+z.work+l.work+r.work)

variable {b : ℕ} (a : Head) (ha : a.live.length = b) (u v : State b)

def wordOf := Emit.payload ((rowField b u.1 u.2.1).bits u.2.2)

def pairOf :=
  ((Emit.child u.2.2 v.2.2).2.reply.ok,wordOf u,wordOf v)

def setup (a : Head) (u : State b) := (serve a (marked u [] [])).2
def pairSetup (a : Head) (u v : State b) :=
  (servePair a (marked u [] []) (marked v [] [])).2

theorem timerSize (w : ℕ) : (Emit.timer w).live.length = w := List.length_replicate

include ha in
theorem serve_eq (hu : Good u) :
    (serve a (marked u [] [])).1 = wordOf u ∧
      setup a u + 2 + Align.oneWork u.2.2 ≤ oneRow u := by
  obtain ⟨bits,_,cost⟩ := loadRow_eq u hu _ _ (timerSize b) (timerSize (depth b)) [] []
  simp only [setup,serve,dimensions_eq a b ha,bits,wordOf,oneRow]
  exact ⟨rfl,by omega⟩

include ha in
theorem servePair_eq (hu : Good u) (hv : Good v) :
    (servePair a (marked u [] []) (marked v [] [])).1 = pairOf u v ∧
      pairSetup a u v + 4 + Align.twoWork u.2.2 v.2.2 ≤ budget u v + twoRows u v := by
  obtain ⟨width,left,right⟩ := inspect_exact u v _ (timerSize b) [] [] [] []
  obtain ⟨_,_,_,reply,cost⟩ := inspect_spec u v _ (timerSize b) [] [] [] []
  obtain ⟨x,_,l⟩ := loadRow_eq u hu _ _ (timerSize b) (timerSize (depth b)) [] []
  obtain ⟨y,_,r⟩ := loadRow_eq v hv _ _ (timerSize b) (timerSize (depth b)) [] []
  simp only [pairSetup,servePair,dimensions_eq a b ha,width,left,right,reply,x,y,pairOf,
    wordOf,twoRows]
  exact ⟨rfl,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.timerSize
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.serve_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.servePair_eq
