import URMRankLoss
import URMSlotRead

namespace URMForestLift.Reduction.Summary.Bits
open Finset
variable {b n k m j : ℕ}

/-- Actual numeric pins, without inactive placeholders. -/
def liveRanks (s : Row b n m) :=
  univ.image fun i : Pins s.1 (Fin m) => (s.2.2.2.2 (token s.1 i)).val

theorem liveRanks_card (s : Row b n m) : (liveRanks s).card = pinCount s := by
  unfold liveRanks pinCount
  have inj : Function.Injective (fun i : Fin (Fintype.card (Token b m) + 1) => i.val) :=
    fun _ _ h => Fin.ext h
  rw [← card_image_of_injective _ inj,image_image] <;> rfl

theorem image_count {I : Type} [Fintype I] (p q : I → ℕ)
    (cmp : ∀ i j, p i ≤ p j ↔ q i ≤ q j) :
    (univ.image p).card = (univ.image q).card := by
  have hp := indexed_count p (id : I → I)
  have hq := indexed_count q (id : I → I)
  rw [index_congr p q cmp] at hp
  exact hp.symm.trans hq

theorem pin_le (s : Row b n m) (x y : Pins s.1 (Fin m)) :
    (decode s).le (token s.1 x) (token s.1 y) = true ↔
    s.2.2.2.2 (token s.1 x) ≤ s.2.2.2.2 (token s.1 y) := by
  have vis (i : Pins s.1 (Fin m)) : live s.1 (token s.1 i) = true := by
    cases i with
    | inl i => exact i.property
    | inr _ => rfl
  simp only [decode,vis,Bool.true_and,decide_eq_true_eq]

def reindexPins {a d : Fin b → Bool} (h : a = d) (g : Equiv.Perm (Fin m)) :
    Pins a (Fin m) ≃ Pins d (Fin m) := by
  subst d
  exact Equiv.sumCongr (Equiv.refl _) g

theorem reindex_token {a d : Fin b → Bool} (h : a = d) (g : Equiv.Perm (Fin m))
    (i : Pins a (Fin m)) :
    token d (reindexPins h g i) = (token a i).map id g := by
  subst d
  cases i <;> rfl

/-- Canonicalization gives an order-preserving bijection of pins.
It need not fix their numeric indices or the names of occurrences. -/
theorem canonical_pins (s : Row b n m) :
    ∃ e : Pins s.1 (Fin m) ≃ Pins (canonical s).1 (Fin m), ∀ i j,
      (canonical s).2.2.2.2 (token (canonical s).1 (e i)) ≤
        (canonical s).2.2.2.2 (token (canonical s).1 (e j)) ↔
      s.2.2.2.2 (token s.1 i) ≤ s.2.2.2.2 (token s.1 j) := by
  have h := canonical_label s
  unfold label at h
  obtain ⟨f,g,eq⟩ := (key_eq _ _ _ _ _ _).mp h
  have same := (agrees_iff (decode (canonical s)) (decode s) f g).mpr eq
  refine ⟨reindexPins (canonical_flags s).1.symm g,fun i j => ?_⟩
  rw [← pin_le,← pin_le s,reindex_token,reindex_token,same.2.2.2.2]

theorem canonical_count (s : Row b n m) : pinCount (canonical s) = pinCount s := by
  obtain ⟨e,cmp⟩ := canonical_pins s
  have all : univ.image e = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩) (mem_univ _)
  rw [← liveRanks_card,← liveRanks_card s]
  unfold liveRanks
  rw [← all,image_image]
  apply image_count
  exact cmp

/-- On either side of a merge the code preserves the distinct pin
count, even if the slots were described using the other child's mask. -/
theorem side_count {I : Type} [Fintype I] (s : Row b n m) (a : Fin b → Bool)
    (ha : a = s.1) (f : Fin m → I) (c : Code (Pins a I))
    (fit : Respects a (decode s) f c) :
    (univ.image fun i : Pins a (Fin m) => (c (expose a f i)).val).card = pinCount s := by
  subst a
  rw [← liveRanks_card]
  apply image_count
  intro i j
  change c (expose s.1 f i) ≤ c (expose s.1 f j) ↔
    s.2.2.2.2 (token s.1 i) ≤ s.2.2.2.2 (token s.1 j)
  rw [← pin_le s,← fit i j,decide_eq_true_eq]

theorem RowJoin.side_counts (s : Row b n m) (t : Row b k j) (c : ↥(RowJoin.orders s t)) :
    (RowJoin.leftValues s t c).card = pinCount s ∧
    (RowJoin.rightValues s t c).card = pinCount t := by
  obtain ⟨_,ok,_,hl,hr⟩ := mem_filter.mp c.property
  exact ⟨side_count s _ rfl _ c.val hl,
    side_count t s.1 (funext fun i => (ok i).2.1.symm) _ c.val hr⟩

theorem Introduce.old_count (s : Row b n m) (c : ↥(Introduce.cells s)) :
    (Introduce.oldValues s c).card = pinCount s :=
  side_count s _ rfl _ c.val (mem_filter.mp c.property).2.2

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.liveRanks_card
#print axioms URMForestLift.Reduction.Summary.Bits.image_count
#print axioms URMForestLift.Reduction.Summary.Bits.pin_le
#print axioms URMForestLift.Reduction.Summary.Bits.reindex_token
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_pins
#print axioms URMForestLift.Reduction.Summary.Bits.canonical_count
#print axioms URMForestLift.Reduction.Summary.Bits.side_count
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.side_counts
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.old_count
