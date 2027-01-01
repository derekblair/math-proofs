import MathProofs.DyadicRank.MomentTwinMask
import MathProofs.DyadicRank.MomentPinSurvey

/-! Compare distinct degrees and probe both representatives at every
listed arc. Equal cardinalities turn these inclusions into equalities. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Cache.Slots.Deferred.Direct Finset Route Sieve.Pinned
variable {n : ℕ}

def probe (b : Panel n) (x y : Fin n) := Route.member (Route.row b x) y

theorem probe_iff (B : Input n) (x y : Fin n) :
    probe (Discovery.prepare B).1 x y = true ↔ y ∈ B x :=
  ((Route.panel_spec B (List.finRange n) (List.finRange n) x (List.mem_finRange x)).1.2 y).trans
    (Discovery.mem_keys B x y)

structure Maps (n : ℕ) where
  left : Fin n → Fin n
  right : Fin n → Fin n

def Maps.Valid (C : Maps n) (B : Input n) : Prop :=
  (∀ x, (B x).toFinset = (B (C.left x)).toFinset) ∧
  (∀ y, sources B y = sources B (C.right y))

def Maps.test (C : Maps n) (B : Input n) (d : PinDegrees n) (b : Panel n) :=
  (List.finRange n).all fun x =>
    (decide (d.outCount x = d.outCount (C.left x)) &&
     decide (d.inCount x = d.inCount (C.right x))) &&
    (B x).all fun y => probe b (C.left x) y && probe b x (C.right y)

theorem Maps.test_iff (C : Maps n) (B : Input n) :
    C.test B (surveyPins B).1 (Discovery.prepare B).1 = true ↔ C.Valid B := by
  simp only [Maps.test,(surveyPins_spec B).1,pinDegrees,List.all_eq_true,List.mem_finRange,
    true_implies,Bool.and_eq_true,decide_eq_true_eq,probe_iff]
  constructor
  · intro h
    constructor
    · intro x
      refine eq_of_subset_of_card_le ?_ (h x).1.1.ge
      intro y hy
      exact List.mem_toFinset.mpr ((h x).2 y (List.mem_toFinset.mp hy)).1
    · intro y
      refine eq_of_subset_of_card_le ?_ (h y).1.2.ge
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,((h x).2 y (mem_filter.mp hx).2).2⟩
  · intro h x
    refine ⟨⟨congrArg card (h.1 x),congrArg card (h.2 x)⟩,fun y hy => ⟨?_,?_⟩⟩
    · rw [← List.mem_toFinset,← h.1 x,List.mem_toFinset]
      exact hy
    · have hm : x ∈ sources B y := mem_filter.mpr ⟨mem_univ _,hy⟩
      rw [h.2 y] at hm
      exact (mem_filter.mp hm).2

end DyadicRank.MomentTwin
