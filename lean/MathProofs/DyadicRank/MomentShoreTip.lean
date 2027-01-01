import MathProofs.DyadicRank.MomentShoreFibers

/-! The leaf only needs the cases of zero and one active role.
The formula never constructs an assignment table. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset Tape.Formula Tape.Ram
open scoped Classical
variable {I V R : Type} [DecidableEq I]
variable (N : V → List V) (E : I → I → Prop) (s : Finset V)
variable (A : Finset I) (M : I → V → Prop)

def eligibleAt (i : I) := s.filter fun x => M i x ∧ (E i i → x ∈ N x)

def tip : Tape.Formula (I × V) :=
  if A = ∅ then .lit 1 else
  if A.card = 1 then gather A (fun i => gather (eligibleAt N E s M i) (fun x => .leaf (i,x)))
  else .lit 0

theorem tip_simple : SimpleFormula (tip N E s A M) := by
  unfold tip
  split
  · exact Or.inr (Or.inl rfl)
  split
  · apply simple_gather
    intro i
    apply simple_gather
    exact fun _ => True.intro
  · exact Or.inl rfl

theorem tip_size (hs : s.card ≤ 1) : (tip N E s A M).size ≤ 6 := by
  unfold tip
  split
  · exact (by decide : 1 ≤ 6)
  split
  next h =>
    have hx (i : I) : (gather (eligibleAt N E s M i)
        (fun x => Tape.Formula.leaf (i,x))).size ≤ 4 := by
      have he : (eligibleAt N E s M i).card ≤ 1 := (card_filter_le _ _).trans hs
      refine (size_gather_le (eligibleAt N E s M i)
        (fun x => Tape.Formula.leaf (i,x)) 2 (fun _ => le_rfl)).trans ?_
      omega
    refine (size_gather_le A _ 4 hx).trans ?_
    omega
  · exact (by decide : 1 ≤ 6)

variable [Fintype I] [Fintype V] [CommRing R]

theorem empty_mass (z : I × V → R) (v : V) : mass z v N E s ∅ M = 1 := by
  have he : placements v N E s ∅ M = {fun _ => v} := by
    ext f
    rw [mem_placements,mem_singleton]
    constructor
    · exact fun h => funext fun i => h.idle i (notMem_empty _)
    · rintro rfl
      constructor <;> simp
  simp [mass,he]

theorem one_mass (z : I × V → R) (v : V) (i : I) :
    mass z v N E s {i} M = ∑ x ∈ eligibleAt N E s M i, z (i,x) := by
  unfold mass
  refine sum_bij (fun f _ => f i) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_placements] at hf
    have hi := mem_singleton_self i
    exact mem_filter.mpr ⟨hf.site i hi,hf.test i hi,hf.arc i hi i hi⟩
  · intro f hf g hg he
    rw [mem_placements] at hf hg
    funext j
    by_cases hj : j = i
    · subst j
      exact he
    · exact (hf.idle j (by simp [hj])).trans (hg.idle j (by simp [hj])).symm
  · intro x hx
    obtain ⟨hs,hm,ha⟩ := mem_filter.mp hx
    refine ⟨fun j => if j = i then x else v,?_,ite_eq_left rfl⟩
    rw [mem_placements]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j hj
      exact ite_eq_right (fun e => hj (mem_singleton.mpr e))
    · simpa using hs
    · simpa using hm
    · simp
    · simpa using ha
  · intro f _
    rw [prod_singleton]

theorem tip_value (z : I × V → R) (v : V) (hs : s.card ≤ 1) :
    value z (tip N E s A M) = mass z v N E s A M := by
  unfold tip
  split
  next h =>
    subst A
    rw [empty_mass,value,Int.cast_one]
  next h =>
    split
    next ha =>
      obtain ⟨i,rfl⟩ := card_eq_one.mp ha
      simp only [one_mass,value_gather,sum_singleton,value]
    next ha =>
      rw [value,Int.cast_zero,mass]
      symm
      refine sum_eq_zero fun f hf => ?_
      rw [mem_placements] at hf
      have hl : A.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
        hf.unique i hi j hj (card_le_one.mp hs _ (hf.site i hi) _ (hf.site j hj))
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega

end DyadicRank.MomentShore
