import URMDirectFineReplay
import URMTagClockCuts
import URMDirectFineExecute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
open Linker.Allocation.Preorder
open EdgeTape.TagClock (Attains)
open Returns (Head)
open Sequential.Serial.Ribbon

/-- Independent observations along paths to the same five final heads.
A cut may fall within an edit, including the last field drain. -/
def Before (x f : List Bool) (n : ℕ) : Prop :=
  ∃ (h : Head) p, Motion.Path h p ⟨x,f⟩ ∧ n = Spindle.cells h

theorem before_max (x f : List Bool) : Attains (Before x f) (x.length+f.length) := by
  refine ⟨⟨⟨x,f⟩,0,.idle _,rfl⟩,?_⟩
  rintro _ ⟨h,_,path,rfl⟩
  exact path.grows

def Cut (x f : File) (n : ℕ) : Prop :=
  ∃ a b c d e, Before x.stack f.stack a ∧ Before x.outClock f.outClock b ∧
    Before x.backClock f.backClock c ∧ Before x.slots f.slots d ∧
    Before x.endpoints f.endpoints e ∧ n = a+b+c+d+e

/-- At any boundary with a replay still to run, project the entire
remaining trace onto the six heads. The lengths of these paths add
to exactly the remaining motion bill. -/
theorem routes {α : Type} {ports : Ports α} {B v : ℕ} {s u : State α}
    {l m : List Bool} {f h : File} {p : ℕ} (run : Replay ports B v s l f u m h p) :
    ∃ i a b c d e,
      Motion.Path ⟨unread s,l⟩ i ⟨unread u,m⟩ ∧
      Motion.Path ⟨(live s).stack,f.stack⟩ a ⟨(live u).stack,h.stack⟩ ∧
      Motion.Path ⟨(live s).outClock,f.outClock⟩ b ⟨(live u).outClock,h.outClock⟩ ∧
      Motion.Path ⟨(live s).backClock,f.backClock⟩ c ⟨(live u).backClock,h.backClock⟩ ∧
      Motion.Path ⟨(live s).slots,f.slots⟩ d ⟨(live u).slots,h.slots⟩ ∧
      Motion.Path ⟨(live s).endpoints,f.endpoints⟩ e ⟨(live u).endpoints,h.endpoints⟩ ∧
      p = i+a+b+c+d+e := by
  induction run with
  | stop =>
    exact ⟨0,0,0,0,0,0,.idle _,.idle _,.idle _,.idle _,.idle _,.idle _,rfl⟩
  | step _ _ src heads _ _ ih =>
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,price⟩ := heads
    obtain ⟨i,j,k,r,t,w,hi,hj,hk,hr,ht,hw,total⟩ := ih
    exact ⟨_,_,_,_,_,_,.chain src hi,.chain ha.1 hj,.chain hb.1 hk,.chain hc.1 hr,
      .chain hd.1 ht,.chain he.1 hw,by omega⟩

theorem boundary_cut {α : Type} {ports : Ports α} {B v : ℕ} {s u : State α}
    {l m : List Bool} {f h : File} {p : ℕ} (run : Replay ports B v s l f u m h p) :
    Cut (live u) h (extent (live s) f) := by
  obtain ⟨_,_,_,_,_,_,_,a,b,c,d,e,_⟩ := routes run
  exact ⟨_,_,_,_,_,⟨_,_,a,rfl⟩,⟨_,_,b,rfl⟩,⟨_,_,c,rfl⟩,⟨_,_,d,rfl⟩,⟨_,_,e,rfl⟩,rfl⟩

theorem cut_max (x f : File) : Attains (Cut x f) (extent x f) := by
  have s := before_max x.stack f.stack
  have a := before_max x.outClock f.outClock
  have b := before_max x.backClock f.backClock
  have u := before_max x.slots f.slots
  have w := before_max x.endpoints f.endpoints
  refine ⟨⟨_,_,_,_,_,s.1,a.1,b.1,u.1,w.1,rfl⟩,?_⟩
  rintro _ ⟨i,j,k,l,m,hi,hj,hk,hl,hm,rfl⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (s.2 i hi) (a.2 j hj)) (b.2 k hk)) (u.2 l hl)) (w.2 m hm)

/-- The bank already owns the source. Add just the five other heads. -/
def Alongside (P : ℕ → Prop) (x f : File) (n : ℕ) : Prop :=
  ∃ i j, P i ∧ Cut x f j ∧ n = i+j

theorem alongside_max {P : ℕ → Prop} {n : ℕ} (peak : Attains P n) (x f : File) :
    Attains (Alongside P x f) (n+extent x f) := by
  have localMax := cut_max x f
  refine ⟨⟨_,_,peak.1,localMax.1,rfl⟩,?_⟩
  rintro _ ⟨i,j,hi,hj,rfl⟩
  exact Nat.add_le_add (peak.2 i hi) (localMax.2 j hj)

open Linker.Producer
variable {t k : ℕ}

/-- Keep the same terminal free sides in the execution and the joint
maximum. The register estimate includes the tape maximum. -/
def Together (P : ℕ → Prop) (top withRegisters cap : ℕ) (o : Outline (t+1) k)
    (xs l : List Bool) : Prop :=
  ∀ {α : Type} (ports : Ports α) (z : α),
    let y := outlineBits o
    let c := Sequential.Serial.Memory.Frame.marks (k+1)
    let start := State.down (y ++ xs) [false,false] c z
    let last := State.done xs [] c (fold ports o z)
    let result := finish ports (boot c (y ++ xs) z)
    ∃ g j, Replay ports (8+9*y.length) (k+1) start l blank last (y.reverse ++ l) g j ∧
      result = ⟨.done,xs,[],c,fold ports o z,charge o+10⟩ ∧
      4+j ≤ result.work ∧ result.work ≤ 19*y.length ∧
      Attains (Alongside P (live last) g) (top + extent (live last) g) ∧
      withRegisters + extent (live last) g ≤ cap

theorem together {P : ℕ → Prop} {top withRegisters cap : ℕ} (peak : Attains P top)
    (o : Outline (t+1) k) (xs l : List Bool)
    (bound : ∀ r, 2*r ≤ 8+9*(outlineBits o).length+4*(k+1) → withRegisters+r ≤ cap) :
    Together P top withRegisters cap o xs l := by
  delta Together
  intro α ports z y c start last result
  obtain ⟨r,_,g,j,run,eq,space,paid,work⟩ := checked ports o xs l z
  have out : result = ⟨.done,xs,[],c,fold ports o z,charge o+10⟩ := by
    unfold result c y
    rw [finish_eq,expand_eq,run_outline]
  refine ⟨g,j,run,out,?_,?_,alongside_max peak _ _,?_⟩
  · rw [out]
    exact paid
  · rw [out]
    exact work
  · rw [eq] at space
    exact bound _ space

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.before_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.cut_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.alongside_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.together
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.routes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.boundary_cut
