import MathProofs.HasseJump.CliqueTerm

/-! # Recovering a partition from the assigned positions

Each position is given by its block and its offset in the block.
The only restriction on the relative order of one item's positions
is that no two consecutive path vertices straddle a block boundary.
-/

namespace HasseJump.Clique.Bipartite
open Finset

variable {m b : ℕ} {a : Fin (3*m) → ℕ}

def Partition (a : Fin (3*m) → ℕ) (b : ℕ) : Prop :=
  ∃ f : Fin (3*m) → Fin m, ∀ j : Fin m,
    (univ.filter (fun i => f i = j)).card = 3 ∧
      ∑ i ∈ univ.filter (fun i => f i = j), a i = b

structure Placement (a : Fin (3*m) → ℕ) (b : ℕ) where
  slot : ∀ i, Fin (a i) → Fin m × Fin b
  within : ∀ i, Function.Injective (slot i)
  separate : ∀ i j x y, slot i x = slot j y → i = j
  full : ∀ z, ∃ i x, slot i x = z
  cuts : ∀ i, ∀ x y : Fin (a i), x.val + 1 = y.val →
    ∀ j : Fin m, ((slot i x).1 ≤ j ↔ (slot i y).1 ≤ j)

namespace Placement

def bin (p : Placement a b) (pos : ∀ i, 0 < a i) (i : Fin (3*m)) : Fin m :=
  (p.slot i ⟨0,pos i⟩).1

theorem constant (p : Placement a b) (pos : ∀ i, 0 < a i)
    (i : Fin (3*m)) (x : Fin (a i)) : (p.slot i x).1 = p.bin pos i := by
  rcases x with ⟨x,hx⟩
  induction x with
  | zero => rfl
  | succ x ih =>
    have prev : x < a i := by omega
    have h := p.cuts i ⟨x,prev⟩ ⟨x+1,hx⟩ rfl
    refine Eq.trans ?_ (ih prev)
    exact le_antisymm ((h (p.slot i ⟨x,prev⟩).1).mp le_rfl)
      ((h (p.slot i ⟨x+1,hx⟩).1).mpr le_rfl)

def positions (p : Placement a b) (i : Fin (3*m)) :=
  univ.image (p.slot i)

theorem size (p : Placement a b) (i : Fin (3*m)) : (p.positions i).card = a i := by
  rw [positions,card_image_of_injective _ (p.within i),card_univ,Fintype.card_fin]

theorem load (p : Placement a b) (pos : ∀ i, 0 < a i) (j : Fin m) :
    ∑ i ∈ univ.filter (fun i => p.bin pos i = j), a i = b := by
  let F := univ.filter (fun i => p.bin pos i = j)
  have cover : F.biUnion p.positions = univ.image (fun x : Fin b => (j,x)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,here⟩ := mem_biUnion.mp hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp here
      refine mem_image.mpr ⟨(p.slot i x).2,mem_univ _,?_⟩
      exact Prod.ext ((p.constant pos i x).trans (mem_filter.mp hi).2).symm rfl
    · intro hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      obtain ⟨i,y,hy⟩ := p.full (j,x)
      have eq : p.bin pos i = j := (p.constant pos i y).symm.trans (congrArg Prod.fst hy)
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩,
        mem_image.mpr ⟨y,mem_univ _,hy⟩⟩
  have inj : Function.Injective (fun x : Fin b => (j,x)) :=
    fun _ _ e => congrArg Prod.snd e
  have disj : (F : Set (Fin (3*m))).PairwiseDisjoint p.positions := by
    intro i _ l _ ne
    rw [Function.onFun,disjoint_left]
    intro z hi hl
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    obtain ⟨y,_,hy⟩ := mem_image.mp hl
    exact ne (p.separate i l x y (hx.trans hy.symm))
  have total := congrArg Finset.card cover
  rw [card_biUnion disj,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at total
  simpa only [size,F] using total

end Placement

theorem three (F : Finset (Fin (3*m))) (pos : 0 < b)
    (lo : ∀ i, b < 4*a i) (hi : ∀ i, 2*a i < b)
    (total : ∑ i ∈ F, a i = b) : F.card = 3 := by
  obtain ⟨x,hx⟩ : F.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at total
    omega
  have low := sum_lt_sum (s := F) (f := fun _ => b) (g := fun i => 4*a i)
    (fun i _ => (lo i).le) ⟨x,hx,lo x⟩
  have high := sum_lt_sum (s := F) (f := fun i => 2*a i) (g := fun _ => b)
    (fun i _ => (hi i).le) ⟨x,hx,hi x⟩
  rw [sum_const,smul_eq_mul,← mul_sum,total] at low high
  have lt : F.card < 4 := lt_of_not_ge fun h => (not_le.mpr low) (Nat.mul_le_mul_right b h)
  have gt : 2 < F.card := lt_of_not_ge fun h => (not_le.mpr high) (Nat.mul_le_mul_right b h)
  omega

theorem recover (p : Placement a b) (pos : 0 < b)
    (lo : ∀ i, b < 4*a i) (hi : ∀ i, 2*a i < b) : Partition a b := by
  have hp (i) : 0 < a i := by have := lo i; omega
  exact ⟨p.bin hp,fun j => ⟨three _ pos lo hi (p.load hp j),p.load hp j⟩⟩

end HasseJump.Clique.Bipartite
