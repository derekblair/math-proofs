import URMStreamPairs
import URMStreamChildGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open TableTape Linker.Template Linker.Producer
variable {b : ℕ} {xs ys : List (State b)}

abbrev PairRun (ys : List (State b)) := Raw.Meter (Tally (Batch b)) × Source ys

def wordPairStep (good : ∀ y ∈ ys, Good y) (f : State b → State b → Tally (Batch b))
    (u : State b) (z : PairRun ys) : PairRun ys :=
  let y := wordKeep z.2 good (f u)
  (⟨group y.1.value z.1.value,z.1.gates+y.1.gates,z.1.tests+y.1.tests⟩,y.2)

def pairStart (s : Source ys) : PairRun ys := (⟨start b,0,0⟩,s)

/-- The right input of each step is the previous step's output.
The empty left fold therefore spends nothing on the right side. -/
theorem wordPairFold (us : List (State b)) (s : Source ys) (good : ∀ y ∈ ys, Good y)
    (f : State b → State b → Tally (Batch b)) :
    us.foldr (wordPairStep good f) (pairStart s) =
      (⟨us.foldr (fun u => group (scanGroups s.val (f u))) (start b),
        us.length * Child.twice Raw.gates ys,us.length * Child.twice Raw.carries ys⟩,s) := by
  induction us with
  | nil => simp only [pairStart,List.foldr_nil,List.length_nil,zero_mul]
  | cons u us ih =>
    rw [List.foldr_cons,ih,List.foldr_cons]
    simp only [wordPairStep,wordKeep_eq,List.length_cons,Nat.succ_mul]

def wordBoth (l : Source xs) (r : Source ys) (gx : ∀ x ∈ xs, Good x) (gy : ∀ y ∈ ys, Good y)
    (f : State b → State b → Tally (Batch b)) : Raw.Meter (Tally (Batch b)) :=
  let z := Child.scan (wordPairStep gy f) (pairStart r) l.val.val (source_valid l gx)
  let a := z.value.value.1.1
  ⟨extra z.value.traffic z.value.control a.value,z.gates+a.gates,z.tests+a.tests⟩

theorem wordBoth_eq (l : Source xs) (r : Source ys) (gx : ∀ x ∈ xs, Good x)
    (gy : ∀ y ∈ ys, Good y) (f : State b → State b → Tally (Batch b)) :
    wordBoth l r gx gy f =
      ⟨scanBoth l.val r.val f,
        Child.twice Raw.gates xs + xs.length * Child.twice Raw.gates ys,
        Child.twice Raw.carries xs + xs.length * Child.twice Raw.carries ys⟩ := by
  have word := Child.scan_eq (wordPairStep gy f) (pairStart r) xs [] l.val.val
    (source_valid l gx) (source_eq l) gx
  have ref := rewind_eq (pairStep f) (start b,r.val) xs [] l.val.val l.val.property (source_eq l)
  simp only [wordBoth,word,wordPairFold,scanBoth,ref,pairStep_fold]

/-- Cancel out the inner batch traffic and decisions. The remaining
scan decisions can be checked from transfers and row counts alone,
even when one table has no rows and the other has a nonempty tape. -/
theorem wordBoth_balance {α : Type} (p : Codec α) (l : Source xs) (r : Source ys)
    (gx : ∀ x ∈ xs, Good x) (gy : ∀ y ∈ ys, Good y)
    (f : State b → State b → Tally (BranchGroup b (List α))) :
    let z := wordBoth l r gx gy (fun x y => view p (f x y))
    let a := batches xs fun x => batches ys (f x)
    2*(z.value.control+z.tests) + a.traffic =
      z.value.traffic + 4*(xs.length+xs.length*ys.length) + 2*a.control := by
  simp only [wordBoth_eq,l.property,r.property,scanBoth_price]
  simp only [view,extra,Child.twice]
  calc
    _ = 4*(checks xs + (xs.map Raw.carries).sum +
        xs.length*(checks ys + (ys.map Raw.carries).sum)) +
        2*(batches xs fun x => batches ys (f x)).control +
        (batches xs fun x => batches ys (f x)).traffic := by ring
    _ = _ := by rw [Raw.controls xs,Raw.controls ys]; ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordPairFold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordBoth_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.wordBoth_balance
