import URMPostorderGraphSignedRows

/-!
All widths, one proposal bit. The list evaluator visits only the
present operand pairs. The scheduled version visits the whole padded
grid, including all missing positions. Both return the unused suffix.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Profiles Trial Script
variable {p w t s : Nat} {es : List (Row p w)}

def unpack (s : Nat) : Word → Option Int
  | true::xs => some (trim s xs).toInt
  | _ => none

theorem decoded (ok : Simple.Promise es) (R : Nat) :
    let s := width es.length w
    unpack s (reply s R (Reference.solve es)) = Reference.solve es := by
  intro s
  cases eq : Reference.solve es with
  | none => rfl
  | some z =>
    obtain ⟨f,_,hf⟩ := ((Reference.optimum es z).mp eq).1
    have le := score f (tree es)
    rw [length ok,Profiles.value,(Degree.root f es).2.1,hf] at le
    change some (trim s (pad R (BitVec.ofInt s z))).toInt = some z
    rw [unpad,signed z le]

def direct (s : Nat) (d : Code p w t) :=
  Readout.answer (compete s s) (offer (Nat.le_refl (Compact.size t)) (Nat.le_refl s)) 1 0 s d

def grid (s : Nat) (d : Code p w t) :=
  let j := Compact.size t
  let a := Keyed.rules (compete s s) (offer (Nat.le_refl j) (Nat.le_refl s))
  let events := rounds (j+(j+1)) d.nodes
  let z := events.foldr (fun u => (jobs a).event j 1 (Trial.value u)) ((emit d [],[]),[])
  Readout.reply s (Readout.find 0 ((z.1.2.headD []).map (Keyed.read j)))

theorem scheduled (s : Nat) (d : Code p w t) : grid s d = direct s d := by
  have decode (xs : List (Keyed.Entry (Compact.size t))) :
      (xs.map Keyed.pack).map (Keyed.read (Compact.size t)) = xs := by
    induction xs with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.map_cons,Keyed.roundtrip,ih]
  have exec := Keyed.scheduled (compete s s)
    (offer (Nat.le_refl (Compact.size t)) (Nat.le_refl s)) 1 d
  dsimp only at exec
  unfold grid
  dsimp only
  rw [exec]
  simp only [List.headD_cons,Readout.root_table,decode,Readout.find_collect,direct,Readout.answer]

def evaluate (padded : Bool) (bits : Word) := (plan bits).map fun x =>
  let s := width (Simple.records x.tree).length x.w
  let out := if padded then grid s x.tree else direct s x.tree
  (x.tail,unpack s out)

theorem packet (ok : Simple.Promise es) (padded : Bool) (tail : Word) :
    evaluate padded (packet es ++ tail) = some (tail,Reference.solve es) := by
  have len := length ok
  have eq := answer ok (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl 1)
  have goal : direct (width es.length w) (tree es) =
      reply (width es.length w) (width es.length w) (Reference.solve es) := eq
  rw [evaluate,plan_eq,Option.map_some]
  simp only [len,scheduled,ite_self,goal,decoded ok]

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.decoded
#print axioms URMBitRun.Graph.Bitmap.scheduled
#print axioms URMBitRun.Graph.Bitmap.evaluate
#print axioms URMBitRun.Graph.Bitmap.packet
