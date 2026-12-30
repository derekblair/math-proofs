import MathProofs.DyadicRank.StoredPathCopy

/-! A descent frame contains the previous top, the other child
and the side taken. The blank stack need not be zeroed. Bit zero
is reserved so that a null top is distinct from every frame. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredTrie (Cell stride fee field field_eq place buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A e t h r b : ℕ} {m : Bank}

structure Stack where
  top : ℕ
  next : ℕ
  mem : Bank
  cost : ℕ

def push (A r b : ℕ) (f : Stack) : Stack :=
  let z := place A f.top r b f.next f.mem
  ⟨z.root,z.next,z.mem,f.cost+z.fee⟩

structure Frame where
  prev : ℕ
  sibling : ℕ
  side : ℕ
  price : ℕ

def read (A : ℕ) (m : Bank) (t : ℕ) : Frame :=
  let a := field A m t 0 A
  let v := field A m t A A
  let u := field A m t (A+A) 1
  ⟨a.1,v.1,u.1,a.2+v.2+u.2⟩

theorem read_eq (hc : Cell A e m t h r b) :
    read A m t = ⟨h,r,b,buildRate A⟩ := by
  have ha := hc.fits
  unfold stride at ha
  simp only [read,field_eq m (by omega : t+0+A < 2^A),field_eq m (by omega : t+A+A < 2^A),
    field_eq m (by omega : t+(A+A)+1 < 2^A),Nat.add_zero,← Nat.add_assoc t A A,
    hc.left,hc.right,hc.mark,buildRate]

def capacity (A d : ℕ) := 1+d*stride A

def step (A : ℕ) := buildRate A + buildRate A + 1

structure Room (A d : ℕ) (f : Stack) : Prop where
  top : f.top < f.next
  size : f.next+d*stride A ≤ f.mem.size
  fits : f.next+d*stride A < 2^A

variable {f : Stack} {d : ℕ}

theorem push_spec (hf : Room A (d+1) f) (hr : r < 2^A) (hb : b < 2^1) :
    let g := push A r b f
    Room A d g ∧ g.top = f.next ∧ g.next = f.next+stride A ∧
    Cell A g.next g.mem g.top f.top r b ∧ Window f.next g.next f.mem g.mem ∧
    g.cost = f.cost+buildRate A := by
  obtain ⟨ht,hm,ha⟩ := hf
  rw [Nat.succ_mul] at hm ha
  obtain ⟨he,hc,hw,hp⟩ := StoredTrie.place_spec (by omega : f.top < 2^A) hr hb
    (by omega : 0 < f.next) (by omega : f.next+stride A ≤ f.mem.size) (by omega)
  have hu : f.next < f.next+stride A := by unfold stride; omega
  dsimp only [push]
  rw [he,hp]
  exact ⟨⟨hu,(by omega : f.next+stride A+d*stride A ≤ f.mem.size).trans_eq hw.size.symm,
    (by omega : f.next+stride A+d*stride A < 2^A)⟩,rfl,rfl,hc,hw,rfl⟩

end DyadicRank.StoredStack
