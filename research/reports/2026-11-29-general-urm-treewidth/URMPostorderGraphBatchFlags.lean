import URMPostorderGraphBatchProbe
import URMPostorderGraphDirectory
import URMPostorderGraphBitmap

/-!
Two applications of a single batch pass on supplied tapes. For edits,
negate the probes and transfer the resulting flags directly to the
slot scanner. For proposals, a validity bit on every raw rival makes
all overloaded entries miss, even if their occupancy bits collide.
No test for absence of duplicates in the probe dictionary is needed.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.BatchProbe
open Trial (Word)
open URMSeparator.Slots (Map)
variable {p t : Nat}

def Fits (p : Nat) (xs : List Nat) := ∀ x ∈ xs, x < 2^p

def labels (p : Nat) (xs : List Nat) := xs.map (BitVec.ofNat p)

theorem namesPass (neg : Bool) {xs ys : List Nat} (hx : Fits p xs) (hy : Fits p ys) :
    Span (step neg) cells (space xs.length ys.length p) (start (labels p xs) (labels p ys))
      (time xs.length ys.length p)
      (.done (Dict.idle (labels p ys)) (xs.map fun x => mark neg (decide (x ∈ ys)))) := by
  have a := pass neg (labels p xs) (labels p ys)
  have eq : answers neg (labels p xs) (labels p ys) =
      xs.map fun x => mark neg (decide (x ∈ ys)) := by
    simp only [answers,labels,List.map_map]
    apply List.map_congr_left
    intro x m
    have iff' : BitVec.ofNat p x ∈ labels p ys ↔ x ∈ ys := by
      rw [labels,List.mem_map]
      constructor
      · rintro ⟨z,hz,e⟩
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hy z hz),Nat.mod_eq_of_lt (hx x m)] at e
        exact e ▸ hz
      · exact fun h => ⟨x,h,rfl⟩
    exact congrArg (mark neg) (decide_eq_decide.mpr iff')
  rw [eq,show (labels p xs).length = xs.length from List.length_map _,
    show (labels p ys).length = ys.length from List.length_map _] at a
  exact a

inductive Route where
  | check (drop : Bool) (file : Word) (f : Write.Fields) (s : State)
  | emit (dict : Probe.State) (e : Edits.State)
  deriving DecidableEq, Repr

def move : Route → Option Route
  | .check d u f s => match step true s with
    | some z => some (.check d u f z)
    | none => match s with
      | .done r flags => some (.emit r ⟨.turn,d,u,[],flags,f⟩)
      | _ => none
  | .emit r e => (Edits.step e).map (.emit r)

def bits : Route → Nat
  | .check _ u f s => 2+u.length+f.size+cells s
  | .emit r e => 2+Probe.cells r+Edits.cells e

/-- Start from the reversed slot file, framed junction names and counted
outside names. Include both the retained dictionary and descriptor data. -/
theorem edits (drop : Bool) (r : Map t) {j out : List Nat} (hj : Fits p j) (ho : Fits p out)
    (f : Write.Fields) :
    let keep := fun x => decide (x ∉ out)
    let u := (Allot.words r j).reverse
    let a := Route.check drop u f (start (labels p j) (labels p out))
    let z := Route.emit (Dict.idle (labels p out)) (Edits.finish drop r j keep f)
    Span move bits (2+space j.length out.length p+(f.size+j.length*(3*t+5)+4))
      a (time j.length out.length p + (Edits.time r j+1)) z ∧ move z = none := by
  intro keep u a z
  let A := space j.length out.length p
  let B := f.size+j.length*(3*t+5)+4
  have h := namesPass true hj ho
  have e : (j.map fun x => mark true (decide (x ∈ out))) = j.map keep := by
    apply List.map_congr_left
    intro x _
    by_cases m : x ∈ out <;> simp [mark,keep,m]
  rw [e] at h
  have k := (Edits.budget drop r j keep f).2
  have small : u.length+f.size ≤ B := by
    have atStart := k.bound (.nil _) (Nat.zero_le _)
    simp only [Edits.cells,Edits.start] at atStart
    unfold u B
    omega
  have saved : Probe.cells (Dict.idle (labels p out)) ≤ A := by
    have atEnd := h.bound h.run (Nat.le_refl _)
    rw [cells] at atEnd
    unfold A
    omega
  have left := h.lift (g := move) (space := bits) (limit := 2+A+B) (.check drop u f)
    (by intro s hs; rw [bits]; unfold A; omega)
    (by intro s z eq; simp only [move,eq])
  have right := k.lift (g := move) (space := bits) (limit := 2+A+B)
    (.emit (Dict.idle (labels p out)))
    (by intro s hs; rw [bits]; unfold B; omega)
    (by intro s z eq; simp only [move,eq,Option.map_some])
  exact ⟨left.append (.next (left.bound left.run (Nat.le_refl _)) rfl right),rfl⟩

open Profiles (Entry catalog cap normal)

def rival (x : Entry t) : BitVec (t+3) :=
  BitVec.cons (Degree.bounded x.1) (BitVec.cons x.2 (Feasible.pack x.1))

private theorem legal (x : Entry t) : Degree.bounded x.1 = true ↔ ∀ i, x.1 i ≤ 1 := by
  simp [Degree.bounded,List.all_eq_true]

theorem matchRival {x : Entry t} (h : x ∈ catalog t) (y : Entry t) :
    rival y = rival x ↔ y = x := by
  have hx := (Profiles.catalog_iff x).mp h
  refine ⟨fun e => ?_,congrArg rival⟩
  have v := congrArg BitVec.msb e
  have b := congrArg (fun z : BitVec (t+3) => (z.setWidth (t+2)).msb) e
  have a := congrArg (fun z : BitVec (t+3) =>
    (Feasible.read ((z.setWidth (t+2)).setWidth (t+1))).load) e
  simp only [rival,BitVec.msb_cons,BitVec.setWidth_cons] at v b a
  have hy := (legal y).mp (v.trans ((legal x).mpr hx))
  rw [Feasible.recover hy,Feasible.recover hx] at a
  exact Prod.ext a b

def dictionary (xs : List (Entry t)) := xs.map rival

/-- The result is precisely the bitmap of the normalized list. The
caller supplies both the catalogue and the raw entries in rival format. -/
theorem normalize (xs : List (Entry t)) :
    Span (step false) cells (space (cap t) xs.length (t+3))
      (start (dictionary (catalog t)) (dictionary xs))
      (time (cap t) xs.length (t+3))
      (.done (Dict.idle (dictionary xs)) (Bitmap.flags (normal xs))) := by
  have a := pass false (dictionary (catalog t)) (dictionary xs)
  have eq : answers false (dictionary (catalog t)) (dictionary xs) =
      Bitmap.flags (normal xs) := by
    simp only [answers,dictionary,List.map_map,Bitmap.flags]
    apply List.map_congr_left
    intro x m
    change decide (rival x ∈ dictionary xs) = decide (x ∈ normal xs)
    apply decide_eq_decide.mpr
    rw [dictionary,List.mem_map,Profiles.normal_iff,
      and_iff_right ((Profiles.catalog_iff x).mp m)]
    exact ⟨fun ⟨y,h,e⟩ => (matchRival m y).mp e ▸ h,fun h => ⟨x,h,rfl⟩⟩
  rw [eq,show (dictionary (catalog t)).length = cap t by
      rw [dictionary,List.length_map,(Profiles.sizes t).2.1,cap],
    show (dictionary xs).length = xs.length from List.length_map _] at a
  exact a

end URMBitRun.Graph.BatchProbe

#print axioms URMBitRun.Graph.BatchProbe.namesPass
#print axioms URMBitRun.Graph.BatchProbe.move
#print axioms URMBitRun.Graph.BatchProbe.edits
#print axioms URMBitRun.Graph.BatchProbe.matchRival
#print axioms URMBitRun.Graph.BatchProbe.normalize
