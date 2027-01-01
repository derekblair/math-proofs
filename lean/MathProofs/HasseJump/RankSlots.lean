import MathProofs.HasseJump.RankIndicator
import MathProofs.HasseJump.Split

/-! # Local tests for an edge partition at fixed ranks -/
namespace HasseJump.Sheets
open Finset SignedDecisions

abbrev Rule (V : Type) := V × V → Bool → Prop
abbrev Weight (V : Type) := V × V → ℤ

variable {V : Type} {E L R : Arcs V} {f g : V → ℕ}

def Checks (p : Rule V) (E : Arcs V) (f : V → ℕ) : Prop :=
  ∀ x y, E x y → f x ≤ f y ∧ p (x,y) (decide (f x = f y))

def Legal (p : Rule V) (E : Arcs V) (f : V → ℕ) : Prop :=
  Checks p E f ∧ OutOk (tied E f) ∧ InOk (tied E f)

theorem legal_iff (p : Rule V) :
    Legal p E f ↔ Real E (tied E f) f ∧ ∀ x y, E x y → p (x,y) (tied E f x y) := by
  constructor
  · rintro ⟨h,ho,hi⟩
    refine ⟨⟨fun _ _ e => (Bool.and_eq_true_iff.mp e).1,ho,hi,fun x y e => ?_⟩,?_⟩
    · simp only [tied,e,Bool.true_and,decide_eq_true_eq,decide_eq_false_iff_not]
      exact ⟨id,fun ne => lt_of_le_of_ne (h x y e).1 ne⟩
    · intro x y e
      simpa only [tied,e,Bool.true_and] using (h x y e).2
  · rintro ⟨h,t⟩
    refine ⟨fun x y e => ⟨?_,?_⟩,h.2.1,h.2.2.1⟩
    · cases b : tied E f x y with
      | true => exact ((h.2.2.2 x y e).1 b).le
      | false => exact ((h.2.2.2 x y e).2 b).le
    · simpa only [tied,e,Bool.true_and] using t x y e

theorem tied_union (L R : Arcs V) (f : V → ℕ) :
    tied (unionR L R) f = unionR (tied L f) (tied R f) := by
  funext x y
  exact Bool.and_or_distrib_right (L x y) (R x y) (decide (f x = f y))

variable [DecidableEq V] [Fintype V] {A : Finset V} {b : List V}

theorem tied_local (s : endsOf E ⊆ A) (h : Same A f g) : tied E f = tied E g := by
  funext x y
  by_cases e : E x y = true
  · obtain ⟨a,c⟩ := arcsOf_true e
    simp only [tied,h.eq (s a) (s c)]
  · simp [tied,Bool.eq_false_iff.mpr e]

theorem legal_local (s : endsOf E ⊆ A) (h : Same A f g) (p : Rule V) :
    Legal p E f ↔ Legal p E g := by
  rw [Legal,Legal,tied_local s h]
  refine and_congr_left fun _ => ?_
  unfold Checks
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun e => ?_
  obtain ⟨a,c⟩ := arcsOf_true e
  simp only [h x (s a) y (s c),h.eq (s a) (s c)]

theorem slots_of_union {S T : Arcs V}
    (dis : ∀ x y, S x y → T x y = false)
    (ho : OutOk (unionR S T)) (hi : InOk (unionR S T)) (b : List V) (f : V → ℕ) :
    compat (stateOf S b f) (stateOf T b f) = true := by
  unfold compat
  rw [Bool.and_eq_true,List.all_eq_true]
  refine ⟨(eqN_iff _ _).mpr rfl,?_⟩
  intro k hk
  have hk' : k < b.length := by
    rw [stateOf,inBits_length] at hk
    exact List.mem_range.mp hk
  simp only [stateOf,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · apply Bool.eq_false_iff.mpr
    intro both
    simp only [Bool.and_eq_true,inBits_getD' hk',decide_eq_true_eq] at both
    obtain ⟨⟨y,a⟩,⟨z,c⟩⟩ := both
    have e := hi b[k] y z (unionR_true.mpr (.inl a)) (unionR_true.mpr (.inr c))
    subst z
    exact Bool.eq_false_iff.mp (dis _ _ a) c
  · apply Bool.eq_false_iff.mpr
    intro both
    simp only [Bool.and_eq_true,outBits_getD' hk',decide_eq_true_eq] at both
    obtain ⟨⟨y,a⟩,⟨z,c⟩⟩ := both
    have e := ho b[k] y z (unionR_true.mpr (.inl a)) (unionR_true.mpr (.inr c))
    subst z
    exact Bool.eq_false_iff.mp (dis _ _ a) c

theorem tied_disjoint (apart : Apart b L R) (f : V → ℕ) :
    ∀ x y, tied L f x y → tied R f x y = false := by
  intro x y a
  simp [tied,apart.1 x y (Bool.and_eq_true_iff.mp a).1]

theorem legal_union (nd : b.Nodup) (apart : Apart b L R) (p : Rule V) :
    Legal p (unionR L R) f ↔ Legal p L f ∧ Legal p R f ∧
      compat (stateOf (tied L f) b f) (stateOf (tied R f) b f) = true := by
  have check : Checks p (unionR L R) f ↔ Checks p L f ∧ Checks p R f := by
    constructor
    · exact fun h => ⟨fun x y a => h x y (unionR_true.mpr (.inl a)),
        fun x y a => h x y (unionR_true.mpr (.inr a))⟩
    · exact fun h x y a => (unionR_true.mp a).elim (h.1 x y) (h.2 x y)
  constructor
  · rintro ⟨c,o,i⟩
    rw [tied_union] at o i
    have lo : ∀ x y, tied L f x y → unionR (tied L f) (tied R f) x y :=
      fun _ _ a => unionR_true.mpr (.inl a)
    have ro : ∀ x y, tied R f x y → unionR (tied L f) (tied R f) x y :=
      fun _ _ a => unionR_true.mpr (.inr a)
    exact ⟨⟨(check.mp c).1,fun x y z a d => o x y z (lo _ _ a) (lo _ _ d),
      fun x y z a d => i x y z (lo _ _ a) (lo _ _ d)⟩,
      ⟨(check.mp c).2,fun x y z a d => o x y z (ro _ _ a) (ro _ _ d),
      fun x y z a d => i x y z (ro _ _ a) (ro _ _ d)⟩,
      slots_of_union (tied_disjoint apart f) o i b f⟩
  · rintro ⟨l,r,c⟩
    obtain ⟨_,h,_⟩ := exists_glue_real b nd L R apart
      ((legal_iff p).mp l).1 ((legal_iff p).mp r).1 c
    rw [Legal,tied_union]
    exact ⟨check.mpr ⟨l.1,r.1⟩,h.2.1,h.2.2.1⟩

omit [DecidableEq V] in
theorem score_add {S T : Arcs V} (w : Weight V) (dis : ∀ x y, S x y → T x y = false) :
    score w (unionR S T) = score w S + score w T ∧
      cardRel (unionR S T) = cardRel S + cardRel T := by
  classical
  have eq : arcsOf (unionR S T) = arcsOf S ∪ arcsOf T := by
    ext ⟨x,y⟩
    simp only [mem_union,mem_arcsOf,unionR_true]
  have h : Disjoint (arcsOf S) (arcsOf T) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ a c
    exact Bool.eq_false_iff.mp (dis x y (mem_arcsOf.mp a)) (mem_arcsOf.mp c)
  simp only [score,cardRel,eq,sum_union h,card_union_of_disjoint h,and_self]

end HasseJump.Sheets
