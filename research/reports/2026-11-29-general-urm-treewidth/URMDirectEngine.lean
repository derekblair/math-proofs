import URMDirectField

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open Linker Linker.Template Linker.Producer
open Sequential.Serial.Memory
variable {t k : ℕ}
abbrev Label (t k : ℕ) := Outline (t+1) k

def pending (m : ℕ) : List (Label t k) → List Bool
  | [] => []
  | o::os => TableTape.pack (keys m (openTree o)).reverse ++ pending m os

structure ProductTable (t k m : ℕ) where
  label : Label t k
  rows : Source (keys m (openTree label))

/-- The typed labels also supply the final endpoint list. Only
the waiting bits are used as a source of parked table data. -/
structure Engine (t k m : ℕ) where
  archive : Archive
  first : Clock (t+1)
  second : Clock (t+1)
  labels : List (Label t k)
  stack : List Bool
  ok : stack = pending m labels
  work : ℕ
  current : Option (ProductTable t k m)

variable {m : ℕ}

def idle (m : ℕ) (s : Archive) (c d : Clock (t+1)) (os : List (Label t k)) (p : ℕ) :
    Engine t k m := ⟨s,c,d,os,pending m os,rfl,p,none⟩

def readyAt (m : ℕ) (o : Label t k) (s : Archive) (c d : Clock (t+1))
    (os : List (Label t k)) (p : ℕ) : Engine t k m :=
  ⟨s,c,d,os,pending m os,rfl,p,some ⟨o,⟨TableTape.packed _,rfl⟩⟩⟩

/-- Only the proof compares the returned clocks and stored bits
with their canonical representatives. -/
theorem normalize (o : Label t k) (s : Archive) (c d : Clock (t+1))
    (os : List (Label t k)) (xs : List Bool) (eq : xs = pending m os)
    (p : ℕ) (r : Source (keys m (openTree o))) (u v : Clock (t+1)) :
    Engine.mk s c d os xs eq p (some ⟨o,r⟩) = readyAt m o s u v os p := by
  have e : c = u := Subtype.ext (c.property.trans u.property.symm)
  have h : d = v := Subtype.ext (d.property.trans v.property.symm)
  have a : r = ⟨TableTape.packed _,rfl⟩ := Subtype.ext r.property
  subst xs
  rw [e,h,a] <;> rfl

/-- The callback consumes one actual layer. Its reference step
and fee are used only to certify the row source for the next call. -/
def finish {α : Type} {codec : Codec α} {ys : List α}
    (a : Param (t+1)) (o : Label t k) (z : Engine t k m)
    (f : Bank → Layer (t+1)) (spec : Bank → Bank)
    (eq : ∀ v, (f v).1 = (spec v,price a m (openTree o)))
    (fits : Handles codec (layer m (openTree o) ys) spec) : Engine t k m :=
  let r := f fresh
  let u := settle z.archive r.1.1 []
  have h := finish_spec (p := codec) (xs := rawStates m (openTree o)) (ys := ys)
    (f := fun x => (f x).1.1) (by
      have e : (fun x => (f x).1.1) = spec := funext fun x => congrArg Prod.fst (eq x)
      rw [e]
      exact fits) z.archive []
  let y := Frame.rawRun (t+1) r.2.1.val (u.1,0)
  have ok := publish m (openTree o) r.2.1 u.1 h.1
  ⟨u.2,⟨y.slots,ok.1⟩,r.2.2,z.labels,z.stack,z.ok,z.work+(r.1.2+y.cost),
    some ⟨o,keepSource y.table.value ok.2.1⟩⟩

theorem finish_eq {α : Type} {codec : Codec α} {ys : List α}
    (a : Param (t+1)) (o : Label t k) (z : Engine t k m)
    (f : Bank → Layer (t+1)) (spec : Bank → Bank)
    (eq : ∀ v, (f v).1 = (spec v,price a m (openTree o)))
    (fits : Handles codec (layer m (openTree o) ys) spec) :
    finish a o z f spec eq fits =
      readyAt m o (settle z.archive (spec fresh) []).2 z.first z.second z.labels
        (z.work+nodeFee a m (openTree o)) := by
  have h := finish_spec (p := codec) (xs := rawStates m (openTree o)) (ys := ys)
    (f := spec) fits z.archive []
  dsimp only [finish]
  rw [normalize (u := z.first) (v := z.second)]
  simp only [eq fresh,(publish m (openTree o) (f fresh).2.1 _ h.1).2.2,nodeFee]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.normalize
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.finish_eq
