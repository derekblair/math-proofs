import MathProofs.DyadicRank.StoredNetCore

/-! Connecting ports to completed outputs emits no instructions. -/
namespace DyadicRank.StoredNet.Net
open Tape.Formula (slot)
variable {I J O K : Type} [CommRing K]

def seq (a : Net I J) (b : Net J O) : Net I O where
  cost := a.cost + b.cost
  pos o := a.cost + b.pos o
  emit := fun {X} k s f u =>
    a.emit k s f (b.emit k (s+a.cost) (fun i => slot X k (s+a.pos i)) u)
  eval := fun v => b.eval (a.eval v)

theorem seq_cost (a : Net I J) (b : Net J O) : (a.seq b).cost = a.cost + b.cost := rfl

theorem seq_eval (a : Net I J) (b : Net J O) (v : I → K) :
    (a.seq b).eval v = b.eval (a.eval v) := rfl

theorem Valid.seq {a : Net I J} {b : Net J O} (ha : a.Valid K) (hb : b.Valid K) :
    (a.seq b).Valid K := by
  refine ⟨fun o => Nat.add_lt_add_left (hb.1 o) _,?_⟩
  intro X _ k s f hf hk x
  rw [seq_cost] at hk
  have hs : s+a.cost ≤ k+1 := by omega
  let g := fun i => slot X k (s+a.pos i)
  have hg (i : J) : Live (s+a.cost) (g i) := live_slot (Nat.add_lt_add_left (ha.1 i) s) hs
  obtain ⟨ua,y,ra,ka,va⟩ := ha.2 f hf hs x
  obtain ⟨ub,z,rb,kb,vb⟩ := hb.2 g hg (by omega) y
  refine ⟨ua.chain ub,z,?_,ka.chain kb (Nat.le_add_right _ _),?_⟩
  · intro u
    exact (ra _).trans (rb u)
  · intro o
    have he : y ∘ g = a.eval (x ∘ f) := funext va
    change z (slot X k (s+(a.cost+b.pos o))) = b.eval (a.eval (x ∘ f)) o
    rw [← Nat.add_assoc,vb,he]

end DyadicRank.StoredNet.Net
