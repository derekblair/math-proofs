import URMStoragePush

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {n m j d : ℕ} {b s : List Bool}

/-- Capture from a pack already in use. The free sides and the
accumulated charge are inherited from the previous consumer. -/
theorem reuse_pick {v : Pack} (ok : linked v d ⟨[],s⟩ []) (a : Bus j) :
    let z := capture (List.ofFn a) [] v
    z.hit = (gather (List.ofFn a) (marks d) ⟨[],s⟩ none 0).hit ∧
      linked z.data d ⟨[],s⟩ [] ∧
      z.data.work ≤ v.work+j*(32*d+9)+3 ∧
      size z.data ≤ size v+7*(j*d) := by
  obtain ⟨hit,back,fee,cap⟩ := capture_spec (List.ofFn a) [] ok
  rw [(gather_spec j d a ⟨[],s⟩ none 0).1] at back
  rw [List.length_ofFn] at fee cap
  exact ⟨hit,back,fee,(Nat.le_add_right _ _).trans cap⟩

structure Files where
  bank : Pack
  regs : Pack

def Files.work (v : Files) := v.bank.work+v.regs.work
def Files.space (v : Files) := size v.bank+size v.regs

def readyFiles (v : Files) (n m : ℕ) (b s : List Bool) :=
  linked v.bank (2+(n+1)) ⟨[],b⟩ [] ∧ linked v.regs (cellBits n m) ⟨[],s⟩ []

def commit (v : Files) (xs : List Bool) : Files := ⟨v.bank,store v.regs xs⟩

theorem commit_spec {v : Files} (ok : readyFiles v n m b s) (x : Cell n m) :
    let xs := record (cellLayout n m) x
    let z := commit v xs
    readyFiles z n m b (xs ++ s) ∧
      z.work = v.work+(10*cellBits n m+2) ∧ z.space ≤ v.space+2*cellBits n m := by
  obtain ⟨done,fee,cap⟩ := store_spec ok.2 (record (cellLayout n m) x)
  rw [record_length] at fee cap
  refine ⟨⟨ok.1,done⟩,?_,?_⟩
  · simp only [Files.work,commit,fee,add_assoc]
  · simp only [Files.space,commit]
    omega

structure Value where
  bits : List Bool
  files : Files
  ports : ℕ

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.reuse_pick
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.commit_spec
