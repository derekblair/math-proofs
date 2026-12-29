import MathProofs.DyadicRank.StoredNetSeq

/-! Both nets read the same prefix. Their output intervals are
disjoint, even when the common input map has repeated addresses. -/
namespace DyadicRank.StoredNet.Net
open Tape.Formula (slot)
variable {I O P K : Type} [CommRing K]

def both (a : Net I O) (b : Net I P) : Net I (O ⊕ P) where
  cost := a.cost + b.cost
  pos := Sum.elim a.pos (fun i => a.cost+b.pos i)
  emit := fun k s f u => a.emit k s f (b.emit k (s+a.cost) f u)
  eval := fun v => Sum.elim (a.eval v) (b.eval v)

theorem both_cost (a : Net I O) (b : Net I P) : (a.both b).cost = a.cost + b.cost := rfl

theorem both_eval (a : Net I O) (b : Net I P) (v : I → K) :
    (a.both b).eval v = Sum.elim (a.eval v) (b.eval v) := rfl

theorem Valid.both {a : Net I O} {b : Net I P} (ha : a.Valid K) (hb : b.Valid K) :
    (a.both b).Valid K := by
  constructor
  · rintro (i|i)
    · exact (ha.1 i).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hb.1 i) _
  intro X _ k s f hf hk x
  rw [both_cost] at hk
  have hs : s+a.cost ≤ k+1 := by omega
  have hg (i : I) := (hf i).weaken (Nat.le_add_right s a.cost)
  obtain ⟨ua,y,ra,ka,va⟩ := ha.2 f hf hs x
  obtain ⟨ub,z,rb,kb,vb⟩ := hb.2 f hg (by omega) y
  refine ⟨ua.chain ub,z,?_,ka.chain kb (Nat.le_add_right _ _),?_⟩
  · intro u
    exact (ra _).trans (rb u)
  · rintro (i|i)
    · exact (kb _ (live_slot (Nat.add_lt_add_left (ha.1 i) s) hs)).trans (va i)
    · have he : y ∘ f = x ∘ f := funext (fun j => ka _ (hf j))
      change z (slot X k (s+(a.cost+b.pos i))) = b.eval (x ∘ f) i
      rw [← Nat.add_assoc,vb,he]

end DyadicRank.StoredNet.Net
