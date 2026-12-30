import MathProofs.DyadicRank.StoredLayerConnect

/-! When the caller supplies a site or the local number in one
of two consecutive vectors, the copy needs only a selector and a
base addition. This avoids installing a dense map at each cut.
The gate writer, token production and transport are separate. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits)
open StoredNet (Layout Net table weight flatten)
open StoredNumber (Reg)
open StoredSink (State drain)
open Tape (Formula)
variable {I O : Type} [Layout O] {n p k t : ℕ}

def flowRate (k : ℕ) := 2*bits (k+1)+7

def flowCharge (k : ℕ) (xs : List (Formula I)) :=
  let es := stream xs
  let w := bits (k+1)
  3*(es.length+1)+moves es*w+copies es*(w+1)+w

theorem flowCharge_le (k : ℕ) (xs : List (Formula I)) :
    flowCharge k xs ≤ (weight xs+1)*flowRate k := by
  obtain ⟨hl,hm,hc⟩ := stream_counts xs
  have he : copies (stream xs) ≤ weight xs := by omega
  let w := bits (k+1)
  calc
    _ ≤ 3*(2*weight xs+1)+weight xs*w+weight xs*(w+1)+w :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hl)) (Nat.mul_le_mul_right w hm))
        (Nat.mul_le_mul_right (w+1) he)) w
    _ ≤ _ := by unfold flowRate w; ring_nf; omega

structure Exit (t : ℕ) where
  sink : State t
  base : ℕ
  next : ℕ
  fee : ℕ

structure Trace (a : Net I O) (r A s : ℕ) (f : I → Reg n p k)
    (x : State t) (z : Exit t) : Prop where
  sound : ∀ u, drain A (a.emit k s f u) x = drain A u z.sink
  names : ∀ o, z.base+(Layout.number o).val = s+a.pos o
  fits : z.base+span O ≤ z.next
  cursor : z.next = s+a.cost
  budget : z.fee ≤ (a.cost+r)*flowRate k

structure Flow (a : Net I O) (r : ℕ) where
  width : span O ≤ a.cost
  pass : {n p k t : ℕ} → (A s : ℕ) → (f : I → Reg n p k) → (x : State t) →
    s+a.cost ≤ k+1 → {z : Exit t // Trace a r A s f x z}

def stage (a : O → Formula I) : Flow (table a) 1 where
  width := table_width a
  pass := by
    intro n p k t A s f x hs
    change s+weight (flatten a) ≤ k+1 at hs
    let y := scan A f (stream (flatten a)) (cursor k s,x)
    let z : Exit t := ⟨y.2,s,(advance k s (weight (flatten a))).1,flowCharge k (flatten a)⟩
    have he : z.next = s+(table a).cost := congrArg Prod.fst (advance_eq hs)
    refine ⟨z,?_,fun _ => rfl,(Nat.add_le_add_left (table_width a) s).trans_eq he.symm,
      he,flowCharge_le k (flatten a)⟩
    intro u
    dsimp only [z,y]
    rw [scan_rows A f _ x hs]
    exact StoredSink.rows_eq A f (flatten a) s u x

end DyadicRank.StoredLayer
