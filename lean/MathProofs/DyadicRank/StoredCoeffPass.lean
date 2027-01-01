import MathProofs.DyadicRank.StoredCoeffTable
import MathProofs.DyadicRank.StoredLayerFork

/-! Retain the existing wiring and gate charges. The extra counter
tracks only the full-adder columns of tensor normalization. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open Batch (bits)
open StoredNet (Layout Net table flatten weight)
open StoredLayer (Token Flow Exit stage stream scan cursor advance moves)
open Tape (Formula)
variable {I O J K : Type} [Layout O] [Layout J] [Layout K]

def wiring (k : ℕ) (es : List (Token I)) :=
  let w := bits (k+1)
  3*(es.length+1)+moves es*w+StoredLayer.copies es*(w+1)+w

structure Pass (a : Net I O) (r : ℕ) where
  flow : Flow a r
  columns : ℕ
  paid : columns ≤ 6*a.cost

def plain (a : O → Formula I) : Pass (table a) 1 :=
  ⟨stage a,0,Nat.zero_le _⟩

def produce (g : O → Packet I) (a : O → Formula I) (h : ∀ i, Matches (g i) (a i)) :
    Pass (table a) 1 where
  columns := (supply g).2
  paid := (supply_spec g a h).2
  flow := {
    width := StoredLayer.table_width a
    pass := by
      intro n p k t A s f x hs
      let es := (supply g).1
      let y := scan A f es (cursor k s,x)
      let z : Exit t := ⟨y.2,s,(advance k s (gates es)).1,wiring k es⟩
      have he : es = stream (flatten a) := (supply_spec g a h).1
      have hn : z.next = s+(table a).cost := by
        change (advance k s (gates es)).1 = _
        rw [he,gates_stream]
        exact congrArg Prod.fst (StoredLayer.advance_eq hs)
      refine ⟨z,?_,fun _ => rfl,(Nat.add_le_add_left (StoredLayer.table_width a) s).trans_eq
        hn.symm,hn,?_⟩
      · intro u
        change s+weight (flatten a) ≤ k+1 at hs
        dsimp only [z,y]
        rw [he,StoredLayer.scan_rows A f _ x hs]
        exact StoredSink.rows_eq A f (flatten a) s u x
      · change wiring k es ≤ _
        rw [he]
        exact StoredLayer.flowCharge_le k (flatten a)
  }

variable {a : Net I J} {r u v : ℕ}

def Pass.seq {d : Net J O} (x : Pass a r) (y : Pass d u) : Pass (a.seq d) (r+u) :=
  ⟨x.flow.seq y.flow,x.columns+y.columns,by
    rw [Net.seq_cost,Nat.mul_add]
    exact Nat.add_le_add x.paid y.paid⟩

def Pass.bind {d : Net (I ⊕ J) O} (x : Pass a r) (y : Pass d u) : Pass (a.bind d) (r+u) :=
  ⟨x.flow.bind y.flow,x.columns+y.columns,by
    rw [Net.bind_cost,Nat.mul_add]
    exact Nat.add_le_add x.paid y.paid⟩

def Pass.fork {c : Net I K} {d : Net (J ⊕ K) O}
    (x : Pass a r) (y : Pass c u) (z : Pass d v) :
    Pass ((a.both c).seq d) (r+u+v) :=
  ⟨x.flow.fork y.flow z.flow,x.columns+y.columns+z.columns,by
    rw [Net.seq_cost,Net.both_cost,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add x.paid y.paid) z.paid⟩

def Pass.reserve (x : Pass a r) (h : r ≤ u) : Pass a u :=
  ⟨x.flow.reserve h,x.columns,x.paid⟩

end DyadicRank.StoredCoeff
