import URMDirectArchive
import URMHandoffInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open URMTreewidth Linker Linker.Producer Linker.Template Dense CodeGen.Roster
open Returns (Head)
open Sequential.Serial.Memory
open KeyBits (tag tag_length)

abbrev InputTape (t : ℕ) := {x : Head // ∃ xs, x.live = tag t xs}

def prefixed (t : ℕ) (xs f : List Bool) : InputTape t := ⟨⟨tag t xs,f⟩,xs,rfl⟩

theorem clocks {t : ℕ} (x : InputTape t) :
    let y := (Slots.splitInput x.val).1
    y.param.live.length = t+1 ∧ y.first.live = Sequential.Serial.Memory.Frame.marks (t+1) ∧
      y.second.live = Sequential.Serial.Memory.Frame.marks (t+1) := by
  obtain ⟨⟨live,free⟩,xs,eq⟩ := x
  change live = tag t xs at eq
  subst live
  simp only [Slots.split_eq,Slots.ready,tag_length,List.length_nil,add_zero] <;> exact ⟨rfl,rfl,rfl⟩

def parameter (t : ℕ) : Param (t+1) :=
  ⟨⟨tag t [],[]⟩,by simp only [tag_length,List.length_nil,add_zero]⟩

/-- The decoder receives the actual prefix remainder and both
reader clocks come from the same split. Neither tables nor trial
states nor a list of admitted tapes occur among the inputs. -/
def production (t B N q m : ℕ) (x : InputTape t) : (IndexTape.Ready m × ℕ) × ℕ :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let a : Param (t+1) := ⟨y.1.param,h.1⟩
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let o := readOutline t k N (slotInput t N q y.1.source.live).1
  let ds := readDense (k+1) q n o.rest
  let g := ds.value.value.length - m
  let u := build a n m o.value ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ []
  let w := release u.archive []
  let z := Handoff.link t N g m (pairs o.value) ds.value.value w.out
  let r := z.1
  ((⟨⟨⟨r.previous.1,g,ds.rest,w.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2.2+u.work+u.trail.work)

theorem production_eq (t B N q m : ℕ) (xs f : List Bool) :
    production t B N q m (prefixed t xs f) =
      (Handoff.readInput t B N q m xs,10*(t+1)+total (nodeFee (parameter t) m)
        (decoded t N (Nat.log 2 q) xs) + delay m (decoded t N (Nat.log 2 q) xs)) := by
  let y := Slots.splitInput (prefixed t xs f).val
  have h := clocks (prefixed t xs f)
  have a : (⟨y.1.param,h.1⟩ : Param (t+1)) = parameter t := by
    apply Subtype.ext
    simp only [y,prefixed,Slots.split_eq,Slots.ready,parameter]
  have src : y.1.source.live = xs := by simp only [y,prefixed,Slots.split_eq,Slots.ready]
  have fee : y.2.2 = 10*(t+1) := by simp only [y,prefixed,Slots.split_eq]
  have work (p : Param (t+1)) (n k : ℕ) (o : Outline (t+1) k) (c d : Clock (t+1)) :
      (build p n m o ⟨[false],2⟩ c d []).work = total (nodeFee p m) (openTree o) :=
    (build p n m o ⟨[false],2⟩ c d []).paid
  have waits (p : Param (t+1)) (n k : ℕ) (o : Outline (t+1) k) (c d : Clock (t+1)) :
      (build p n m o ⟨[false],2⟩ c d []).trail.work = delay m (openTree o) :=
    (build p n m o ⟨[false],2⟩ c d []).trail.paid
  unfold y at a src fee
  simp only [production,release_eq,work,waits,src,fee,a,Handoff.readInput,Handoff.readAt] <;> rfl

def run (t B N q m : ℕ) (x : InputTape t) : Linked m × ℕ :=
  let z := production t B N q m x
  (z.1.1.previous.result,z.2)

theorem run_eq (t B N q m : ℕ) (xs f : List Bool) :
    run t B N q m (prefixed t xs f) =
      ((Handoff.readInput t B N q m xs).1.previous.result,
        10*(t+1)+total (nodeFee (parameter t) m) (decoded t N (Nat.log 2 q) xs) +
        delay m (decoded t N (Nat.log 2 q) xs)) := by
  rw [run,production_eq]

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem unread (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (tail f : List Bool) :
    (run t B td.nodeCount (Fintype.card V) td.introEdges.card
      (prefixed t (Allocation.namedInput B td a Q D ++ tail) f)).1.rest = tail := by
  simp only [run_eq,Handoff.read_eq,Fused.read_eq,Attach.read_eq,IndexTape.read_previous]
  exact OperandTape.preserve_tail valid B a Q D tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.clocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.production_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.unread
