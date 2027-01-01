import MathProofs.DyadicRank.StoredNetTable

/-! Extend the view of the inputs with a table of newly bound
columns. In particular the endpoint sites need no per-cut copy. -/
namespace DyadicRank.StoredNet.Net
open Tape.Formula (File slot)
variable {I J O K : Type} [CommRing K]

def bind (a : Net I J) (b : Net (I ⊕ J) O) : Net I O where
  cost := a.cost + b.cost
  pos o := a.cost + b.pos o
  emit := fun {X} k s f u =>
    a.emit k s f (b.emit k (s+a.cost) (Sum.elim f (fun i => slot X k (s+a.pos i))) u)
  eval := fun v => b.eval (Sum.elim v (a.eval v))

theorem bind_cost (a : Net I J) (b : Net (I ⊕ J) O) :
    (a.bind b).cost = a.cost + b.cost := rfl

theorem bind_eval (a : Net I J) (b : Net (I ⊕ J) O) (v : I → K) :
    (a.bind b).eval v = b.eval (Sum.elim v (a.eval v)) := rfl

theorem Valid.bind {a : Net I J} {b : Net (I ⊕ J) O} (ha : a.Valid K) (hb : b.Valid K) :
    (a.bind b).Valid K := by
  refine ⟨fun o => Nat.add_lt_add_left (hb.1 o) _,?_⟩
  intro X _ k s f hf hk x
  rw [bind_cost] at hk
  have hs : s+a.cost ≤ k+1 := by omega
  let g : I ⊕ J → File X k := Sum.elim f (fun i => slot X k (s+a.pos i))
  have hg : ∀ i, Live (s+a.cost) (g i) := by
    rintro (i|i)
    · exact (hf i).weaken (Nat.le_add_right _ _)
    · exact live_slot (Nat.add_lt_add_left (ha.1 i) s) hs
  obtain ⟨ua,y,ra,ka,va⟩ := ha.2 f hf hs x
  obtain ⟨ub,z,rb,kb,vb⟩ := hb.2 g hg (by omega) y
  refine ⟨ua.chain ub,z,?_,ka.chain kb (Nat.le_add_right _ _),?_⟩
  · intro u
    exact (ra _).trans (rb u)
  · intro o
    have he : y ∘ g = Sum.elim (x ∘ f) (a.eval (x ∘ f)) := by
      funext i
      cases i with
      | inl j => exact ka _ (hf j)
      | inr j => exact va j
    rw [bind_eval,← he]
    change z (slot X k (s+(a.cost+b.pos o))) = _
    rw [← Nat.add_assoc,vb]

end DyadicRank.StoredNet.Net
