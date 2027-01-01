import URMRoomDeck
import URMRelaySpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
open Routing
open Spindle (Pack linked)
open Memory.Frame (marks)
variable {n m j A R p : ℕ} {v : Files} {b s : List Bool}

/-- An arbitrary prefix of the selector on the actual incoming
pack, including the free sides left by earlier calls. Allow a
grouped boundary or any interior elementary pause. -/
def Seen (v : Pack) (xs : List Bool) (p : ℕ) : Prop :=
  (∃ y q, Path (beginPick xs [] v) v.work y q ∧ physical y = p) ∨
    ∃ i, Relay.physical (Relay.after i (Relay.entry (beginPick xs [] v))) = p

def PairSeen (v : Files) (x : Wire) (p : ℕ) : Prop :=
  ∃ a c, Seen v.bank x.edges a ∧ Seen v.regs x.regs c ∧ a+c = p

/-- The two operands and bypass of issueBoth. Pauses can be
chosen independently, even in two calls using the same pack. -/
def FiveSeen (u : List Bool) (v : Files) (w : Raw.Op) (p : ℕ) : Prop :=
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy u
  let r := portCopy l.kept
  let z : Wire := ⟨a.kept,e.kept,w.left.regs⟩
  let x := readPin l.made v z
  let y := readPin r.made x.files w.right
  ∃ i k t, PairSeen v z i ∧ PairSeen x.files w.right k ∧ Seen y.files.bank e.made t ∧ i+k+t = p

theorem seen_end (v : Pack) (xs : List Bool) : ∃ p, Seen v xs p :=
  ⟨_,Or.inl ⟨_,_,capture_path xs [] v,rfl⟩⟩

theorem pair_end (v : Files) (x : Wire) : ∃ p, PairSeen v x p := by
  obtain ⟨a,h⟩ := seen_end v.bank x.edges
  obtain ⟨c,g⟩ := seen_end v.regs x.regs
  exact ⟨a+c,a,c,h,g,rfl⟩

theorem five_end (u : List Bool) (v : Files) (w : Raw.Op) : ∃ p, FiveSeen u v w p := by
  let x := readPin u v w.left
  let y := readPin u x.files w.right
  obtain ⟨i,h⟩ := pair_end v w.left
  obtain ⟨k,g⟩ := pair_end x.files w.right
  obtain ⟨t,f⟩ := seen_end y.files.bank w.left.edges
  have eta (z : Wire) : Wire.mk z.base z.edges z.regs = z := rfl
  simp only [FiveSeen,portCopy_eq,duplicate_eq,eta]
  exact ⟨i+k+t,i,k,t,h,g,f,rfl⟩

theorem seen_le {L d : ℕ} {a : Pack} {xs : List Bool}
    (ok : linked a d ⟨[],s⟩ []) (h : Bounded L d a) (cut : Seen a xs p) :
    p ≤ xs.length+2*L+6*d := by
  rcases cut with ⟨y,q,tr,rfl⟩ | ⟨i,rfl⟩
  · simpa only [List.length_nil,add_zero] using pick_prefix h ok xs [] tr
  · simpa only [List.length_nil,add_zero] using Relay.pick_prefix h ok xs [] i

def bank (n m A : ℕ) := m+2*A+6*(2+(n+1))
def regs (n m j R : ℕ) := j+2*R+6*cellBits n m

theorem pair_le (ok : readyFiles v n m b s) (h : Limits n m A R v)
    (x : PinWord n m j) (cut : PairSeen v (wire x) p) :
    p ≤ bank n m A+regs n m j R := by
  obtain ⟨a,c,ha,hc,rfl⟩ := cut
  simpa only [wire,List.length_ofFn,bank,regs] using
    Nat.add_le_add (seen_le ok.1 h.1 ha) (seen_le ok.2 h.2 hc)

theorem five_le (ok : readyFiles v n m b s) (h : Limits n m A R v)
    (w : Block n m j) (cut : FiveSeen (marks (2+(n+1))) v (encode w) p) :
    p ≤ 3*bank n m A+2*regs n m j R := by
  have one := (readPin_spec ok w.left).2.1
  have two := (readPin_spec one w.right).2.1
  have l := read ok h (marks (2+(n+1))) (wire w.left)
  have r := read one l (marks (2+(n+1))) (wire w.right)
  have eta (z : Wire) : Wire.mk z.base z.edges z.regs = z := rfl
  simp only [FiveSeen,encode,portCopy_eq,duplicate_eq,eta] at cut
  obtain ⟨i,k,t,hi,hk,ht,rfl⟩ := cut
  have x := pair_le ok h w.left hi
  have y := pair_le one l w.right hk
  have z : t ≤ bank n m A := by
    simpa only [wire,List.length_ofFn,bank] using seen_le two.1 r.1 ht
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.seen_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.pair_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.five_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.seen_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.pair_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.five_le
