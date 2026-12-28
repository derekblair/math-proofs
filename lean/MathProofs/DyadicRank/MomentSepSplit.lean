import MathProofs.DyadicRank.MomentSepMask

/-! Each internal node is again a rectangle on the original
input. Its signed range is bounded without adding magnitudes. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open Route (Input)
open Sieve.Pinned
variable {n p : ℕ} {a b c : Flag n}

def Partition (a b c : Flag n) :=
  ∀ (x : Fin n) (t : ℤ), (if a x then t else 0) + (if b x then t else 0) = if c x then t else 0

theorem partition_all (S : Finset (Fin n)) : Partition (hub S) (away S) allV := by
  intro x t
  by_cases h : x ∈ S <;> simp [hub,away,allV,h]

theorem partition_away (S : Finset (Fin n)) (f : Flag n) :
    Partition (outer S f false) (outer S f true) (away S) := by
  intro x t
  cases h : f x <;> simp [outer,away,h]

theorem partition_inner (S : Finset (Fin n)) (f : Flag n) (k : Bool) :
    Partition (inner S f k) (outer S f (!k)) allV := by
  intro x t
  by_cases he : x ∈ S <;> cases k <;> cases h : f x <;> simp [inner,outer,allV,h,he]

def Adds (N : Input n) (l r w : Rows n p) :=
  ∀ i x, entry N l i x + entry N r i x = entry N w i x

theorem adds_of (N : Input n) (l r w : Rows n p)
    (h : ∀ x y g, summand N l x y g + summand N r x y g = summand N w x y g) :
    Adds N l r w := by
  intro i v
  unfold entry
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases he : imageOf x y g i = v
  · simp only [ite_eq_left he,h]
  · simp only [ite_eq_right he,add_zero]

theorem split_source (N : Input n) (w : Rows n p) (d : Flag n) (h : Partition a b c) :
    Adds N (box w a d) (box w b d) (box w c d) := by
  refine adds_of _ _ _ _ fun x y g => ?_
  cases hd : d y
  · simp [on_box,hd]
  · simpa only [on_box,and_iff_left hd] using h x (summand N w x y g)

theorem split_target (N : Input n) (w : Rows n p) (d : Flag n) (h : Partition a b c) :
    Adds N (box w d a) (box w d b) (box w d c) := by
  refine adds_of _ _ _ _ fun x y g => ?_
  cases hd : d x
  · simp [on_box,hd]
  · simpa only [on_box,and_iff_right hd] using h y (summand N w x y g)

end DyadicRank.MomentSep
