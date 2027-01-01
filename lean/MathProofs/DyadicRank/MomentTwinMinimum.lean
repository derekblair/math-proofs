import MathProofs.DyadicRank.MomentTwinCanonical

/-! At a fixed diagonal any validated label map can only refine
the canonical partition. This includes maps that are not idempotent. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset
open Route (Input)
variable {n : ℕ}

theorem image_le (f g : Fin n → Fin n) (h : ∀ x, f x = f (g x)) :
    (univ.image f).card ≤ (univ.image g).card := by
  have hs : univ.image f ⊆ (univ.image g).image f := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨g x,mem_image_of_mem g (mem_univ x),(h x).symm⟩
  exact (card_le_card hs).trans card_image_le

theorem canonical_min {B : Input n} {C : Maps n} (h : C.Valid B) :
    (canonical B).volume ≤ C.volume := by
  have hl (x : Fin n) : (canonical B).left x = (canonical B).left (C.left x) :=
    (canonical_left B x _).mpr (h.1 x)
  have hr (y : Fin n) : (canonical B).right y = (canonical B).right (C.right y) :=
    (canonical_right B y _).mpr (h.2 y)
  exact Nat.mul_le_mul_right (n+1)
    (Nat.mul_le_mul (image_le _ _ hl) (image_le _ _ hr))

def discover (B : Input n) :=
  let c := transpose B
  let r := transpose c.1
  (Maps.mk (names r.1) (names c.1),c.2+r.2+nameFee c.1+nameFee r.1)

def findPrice (n e h : ℕ) :=
  transposePrice n e h + transposePrice n e h + namePrice n e h + namePrice n e h

theorem discover_spec (B : Input n) {e : ℕ} (he : Arena.entries B ≤ e) :
    (discover B).1 = canonical B ∧ (discover B).2 ≤ findPrice n e (Batch.bits n) := by
  have hc := (transpose_length B).trans he
  have hr := (transpose_length (transpose B).1).trans hc
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((transpose_bound B).trans (transpose_mono n _ he))
    ((transpose_bound (transpose B).1).trans (transpose_mono n _ hc)))
    (nameFee_le hc)) (nameFee_le hr)⟩

end DyadicRank.MomentTwin
