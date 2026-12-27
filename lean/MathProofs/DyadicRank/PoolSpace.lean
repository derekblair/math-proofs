import MathProofs.DyadicRank.PoolProgram

/-! Both banks are counted in full. Split the payload into old
words, the componentwise minimum reservation and unused slots.
The two maxima need not be reached by the same call. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Packed (payloadBits headWidth dataWidth)
variable {n : ℕ} {α : Type} {a : Store n} {d : Need}
variable {P : α → Prop} {f : Program n α}

def capacityBits (a : Store n) := payloadBits n a.mem.headers.size a.mem.images.size

def occupiedBits (a : Store n) := payloadBits n a.top.heads.val a.top.data.val

def unusedBits (a : Store n) (d : Need) :=
  payloadBits n (a.mem.headers.size - (a.top.heads.val+d.heads))
    (a.mem.images.size - (a.top.data.val+d.data))

theorem space (h : Fits a d) :
    capacityBits a = occupiedBits a + payloadBits n d.heads d.data + unusedBits a d := by
  have hh := Nat.add_sub_of_le h.1
  have hd := Nat.add_sub_of_le h.2
  unfold capacityBits
  rw [← hh,← hd]
  unfold occupiedBits unusedBits payloadBits
  ring

theorem Spec.space_iff (hf : Spec f d P) (ha : Valid a) :
    (∃ x, (f a).1 = some x ∧ P x) ↔
      d.heads ≤ a.mem.headers.size-a.top.heads.val ∧
      d.data ≤ a.mem.images.size-a.top.data.val := by
  rw [hf.success ha,Fits]
  have hl := ha.left
  have hr := ha.right
  omega

theorem Spec.overflow (hf : Spec f d P) (ha : Valid a)
    (h : 2^headWidth n ≤ a.top.heads.val+d.heads ∨ 2^dataWidth n ≤ a.top.data.val+d.data) :
    (f a).1 = none := by
  apply (hf.failure ha).mpr
  intro he
  exact h.elim (fun hh => (he.1.trans_lt ha.heads).not_ge hh)
    (fun hu => (he.2.trans_lt ha.data).not_ge hu)

theorem Spec.capacity (hf : Spec f d P) (ha : Valid a) :
    capacityBits (f a).2 = capacityBits a := by
  have h := (hf a ha).1
  simp only [capacityBits,h.heads,h.data]

end DyadicRank.Sieve.Pinned.Discovery.Pool
