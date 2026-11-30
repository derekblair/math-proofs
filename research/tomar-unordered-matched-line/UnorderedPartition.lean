import Mathlib.Logic.ExistsUnique

namespace TomarPartition

variable {Point Block : Type}
variable (on : Block → Point → Prop) (shared p : Point → Prop)

/-- A row covers each point off the shared line exactly once, and
does not use any point on that line. -/
def PartitionOff : Prop :=
  (∀ i x, shared x → ¬ on i x) ∧
  (∀ x, ¬ shared x → ∃! i, on i x)

/-- Each block chooses its unique contact with the plane. All allowed
plane contacts and all points outside the plane have multiplicity one. -/
def PlaneRow : Prop :=
  (∀ i x, shared x → ¬ on i x) ∧
  (∀ i, ∃! x, p x ∧ on i x) ∧
  (∀ x, p x → ¬ shared x → ∃! i, on i x) ∧
  (∀ x, ¬ p x → ∃! i, on i x)

theorem planeRow_iff_partition
    (sharedInside : ∀ x, shared x → p x)
    (lineMeets : ∀ i, (∀ x, on i x → p x) → ∃ x, shared x ∧ on i x)
    (exteriorUnique : ∀ i, ¬ (∀ x, on i x → p x) → ∃! x, p x ∧ on i x) :
    PlaneRow on shared p ↔ PartitionOff on shared := by
  constructor
  · rintro ⟨avoid, _, within, outside⟩
    refine ⟨avoid, ?_⟩
    intro x notShared
    by_cases inP : p x
    · exact within x inP notShared
    · exact outside x inP
  · rintro ⟨avoid, partition⟩
    refine ⟨avoid, ?_, ?_, ?_⟩
    · intro i
      apply exteriorUnique i
      intro contained
      obtain ⟨x, onLine, inBlock⟩ := lineMeets i contained
      exact avoid i x onLine inBlock
    · intro x _ h
      exact partition x h
    · intro x h
      exact partition x (fun hs => h (sharedInside x hs))

theorem matchedReversal (q : Point → Prop)
    (ps : ∀ x, shared x → p x)
    (pl : ∀ i, (∀ x, on i x → p x) → ∃ x, shared x ∧ on i x)
    (pe : ∀ i, ¬ (∀ x, on i x → p x) → ∃! x, p x ∧ on i x)
    (qs : ∀ x, shared x → q x)
    (ql : ∀ i, (∀ x, on i x → q x) → ∃ x, shared x ∧ on i x)
    (qe : ∀ i, ¬ (∀ x, on i x → q x) → ∃! x, q x ∧ on i x) :
    PlaneRow on shared p ↔ PlaneRow on shared q :=
  (planeRow_iff_partition on shared p ps pl pe).trans
    (planeRow_iff_partition on shared q qs ql qe).symm

#print axioms planeRow_iff_partition
#print axioms matchedReversal
end TomarPartition
