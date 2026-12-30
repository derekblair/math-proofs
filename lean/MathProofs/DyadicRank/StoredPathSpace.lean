import MathProofs.DyadicRank.StoredTrieProbe

/-! One append-only allocation frontier. The same units reserve both
storage and work. A paid step may consume no space, as for a probe. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredTrie (stride node buildRate place Cell)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)

structure Heap where
  endPos : ℕ
  mem : Bank
  fee : ℕ

def rate (A : ℕ) := 2*node A + buildRate A + 2*A + 5

structure Room (A : ℕ) (s : Heap) (k : ℕ) : Prop where
  pos : 0 < s.endPos
  size : s.endPos+k*stride A ≤ s.mem.size
  fits : s.endPos+k*stride A < 2^A

structure Step (A : ℕ) (s t : Heap) (k : ℕ) : Prop where
  up : s.endPos ≤ t.endPos
  bound : t.endPos ≤ s.endPos+k*stride A
  edit : Window s.endPos t.endPos s.mem t.mem
  cost : t.fee ≤ s.fee+k*rate A

variable {A k l x y tag : ℕ} {s t u : Heap}

theorem Room.less (h : Room A s k) (hl : l ≤ k) : Room A s l :=
  let hh := Nat.add_le_add_left (Nat.mul_le_mul_right (stride A) hl) s.endPos
  ⟨h.pos,hh.trans h.size,hh.trans_lt h.fits⟩

theorem Step.refl (A : ℕ) (s : Heap) : Step A s s 0 :=
  ⟨le_rfl,Nat.le_add_right _ _,Window.refl _ _ _,Nat.le_add_right _ _⟩

theorem Step.more (h : Step A s t k) (hl : k ≤ l) : Step A s t l :=
  ⟨h.up,h.bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _),h.edit,
    h.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩

theorem Step.next (h : Step A s t k) (hr : Room A s (k+l)) : Room A t l := by
  have he := Nat.add_le_add_right h.bound (l*stride A)
  rw [Nat.add_assoc,← Nat.add_mul] at he
  exact ⟨hr.pos.trans_le h.up,(he.trans hr.size).trans_eq h.edit.size.symm,he.trans_lt hr.fits⟩

theorem Step.thenDo (h : Step A s t k) (g : Step A t u l) : Step A s u (k+l) := by
  refine ⟨h.up.trans g.up,?_,(h.edit.widen le_rfl g.up).trans (g.edit.widen h.up le_rfl),?_⟩
  · rw [Nat.add_mul,← Nat.add_assoc]
    exact g.bound.trans (Nat.add_le_add_right h.bound _)
  · rw [Nat.add_mul,← Nat.add_assoc]
    exact g.cost.trans (Nat.add_le_add_right h.cost _)

def tick (s : Heap) (p : ℕ) := {s with fee := s.fee+p}

theorem tick_spec (s : Heap) {p : ℕ} (hp : p ≤ k*rate A) : Step A s (tick s p) k :=
  ⟨le_rfl,Nat.le_add_right _ _,Window.refl _ _ _,Nat.add_le_add_left hp _⟩

def emit (A x y tag : ℕ) (s : Heap) : Heap :=
  let z := place A x y tag s.endPos s.mem
  ⟨z.next,z.mem,s.fee+z.fee⟩

theorem emit_spec (hx : x < 2^A) (hy : y < 2^A) (ht : tag < 2^1)
    (hr : Room A s 1) :
    let t := emit A x y tag s
    Step A s t 1 ∧ Cell A t.endPos t.mem s.endPos x y tag := by
  obtain ⟨hp,hm,ha⟩ := hr
  rw [Nat.one_mul] at hm ha
  obtain ⟨he,hi,hw,hc⟩ := StoredTrie.place_spec hx hy ht hp hm ha
  dsimp only [emit]
  rw [he,hc]
  refine ⟨⟨Nat.le_add_right _ _,by rw [Nat.one_mul],hw,Nat.add_le_add_left ?_ _⟩,hi⟩
  rw [Nat.one_mul,rate]
  omega

end DyadicRank.StoredPath
