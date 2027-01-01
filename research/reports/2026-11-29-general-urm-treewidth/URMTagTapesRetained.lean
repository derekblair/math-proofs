import URMTagTapesCuts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head)
open Forest.Stream.Spool.Direct
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer)
open Linker.Producer Dense

/-- Read all the final extents together. The generator's tag head
has become the spent tag head in the fold. -/
def retained (k N n m g : ℕ) (w data edges : Head) :=
  let x := Header.convert ⟨KeyBits.tag N [],[]⟩ [] []
  let r := generate (k+1) w
  let z := transfer data (Motion.fresh [])
  let a := ReverseBank.fold (k+1+k) n m g r.2.1.tags z.dst edges
    (Motion.fresh []) (ReverseBank.saved m g []) 0 0
  Header.NodeClock.footprint x (Header.NodeClock.receive x.spare) + retired (k+1) w +
    (cells z.src + cells a.tags + cells a.data + cells a.edges + cells a.scratch)

theorem retained_eq (k N q n m g : ℕ) (w data edges : Head)
    (fit : q < 2^(k+1)) (eq : w.live = List.ofFn (digits (k+1) q)) :
    retained k N n m g w data edges = Header.NodeClock.room N + (cells w+5*(k+1)) +
      ReverseBank.retained (k+1+k) n m g (pairTags (k+1) q).value data edges := by
  obtain ⟨_,_,_,node,_,_⟩ := Header.NodeClock.checked N
  obtain ⟨_,_,tags,_,_,_,_,_,_,_⟩ := checked (Nat.succ_pos k) q fit w eq
  rw [supply_eq q fit w eq] at tags
  simp only [retained,node,retired_eq q (Nat.succ_pos k) fit w eq,tags,
    ReverseBank.retained,send_eq,List.append_nil]

variable {V : Type} [LinearOrder V] [Fintype V]

def CombinedPeak (k N n m g H : ℕ) (w : Head) (ds : List Bool)
    (es : List (Bus ((k+1)+(k+1)))) : Prop :=
  ∀ f : List Bool,
    let y := retained k N n m g w ⟨ds,f⟩ (Motion.fresh (words es).reverse)
    y = combined (k+1) N H (H*((k+1)+(k+1))) (H*ReverseBank.width n) (words es).length w+f.length ∧
      Attains (Cut (k := k+1+k) (k+1) N H w ds f es) y

theorem combined_peak (N n m g : ℕ) (w : Head)
    (eq : w.live = List.ofFn (digits (vertexLog V+1) (Fintype.card V)))
    (a : Input V) (Q D : Finset (Sym2 V))
    (es : List (Bus ((vertexLog V+1)+(vertexLog V+1)))) :
    CombinedPeak (vertexLog V) N n m g (allPairs V).card w (denseBits n a Q D) es := by
  let k := vertexLog V
  let q := Fintype.card V
  have fit : q < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have peak := ReverseBank.peak (w := k+1+k) m g (inputRows (edgeCode V) n a Q D) es
  obtain ⟨ts,data,len⟩ := ReverseBank.input_columns n a Q D
  rw [ts,data,len] at peak
  intro f y
  have cuts := cut_max (k := k+1+k) q N (Nat.succ_pos k) fit w eq (denseBits n a Q D) f es
  have h : count q = (allPairs V).card := count_named V
  have size := (ReverseBank.lengths (inputRows (edgeCode V) n a Q D)).2
  rw [data,len] at size
  rw [h,size] at cuts
  have endSize := retained_eq k N q n m g w ⟨denseBits n a Q D,f⟩ (Motion.fresh (words es).reverse) fit eq
  rw [(peak f).1,← add_assoc] at endSize
  refine ⟨endSize,?_⟩
  rw [show y = _ from endSize]
  exact cuts

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.retained_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.combined_peak
