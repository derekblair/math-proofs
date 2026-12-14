import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
namespace HexDensity
def Pattern (p : Fin 6 → Prop) : Prop :=
  (p 0 ∧ p 1 ∧ p 3 ∧ p 4) ∨
  (p 1 ∧ p 2 ∧ p 4 ∧ p 5) ∨
  (p 2 ∧ p 3 ∧ p 5 ∧ p 0)

theorem pattern_or_two_bad (p : Fin 6 → Prop) :
    Pattern p ∨ ∃ (x y : Fin 6), x ≠ y ∧ ¬p x ∧ ¬p y := by
  classical
  by_contra H
  have hpair (x y : Fin 6) (h : x ≠ y) : p x ∨ p y := by
    by_contra h'
    exact H (.inr ⟨x,y,h,fun hx => h' (.inl hx),fun hy => h' (.inr hy)⟩)
  apply H
  left
  unfold Pattern
  by_cases h0 : p 0
  · by_cases h1 : p 1
    · by_cases h3 : p 3
      · by_cases h4 : p 4
        · exact .inl ⟨h0,h1,h3,h4⟩
        · exact .inr (.inr ⟨(hpair 4 2 (by decide)).resolve_left h4,h3,
                     (hpair 4 5 (by decide)).resolve_left h4,h0⟩)
      · exact .inr (.inl ⟨h1,(hpair 3 2 (by decide)).resolve_left h3,
                   (hpair 3 4 (by decide)).resolve_left h3,
                   (hpair 3 5 (by decide)).resolve_left h3⟩)
    · exact .inr (.inr ⟨(hpair 1 2 (by decide)).resolve_left h1,
                 (hpair 1 3 (by decide)).resolve_left h1,
                 (hpair 1 5 (by decide)).resolve_left h1,h0⟩)
  · exact .inr (.inl ⟨(hpair 0 1 (by decide)).resolve_left h0,
               (hpair 0 2 (by decide)).resolve_left h0,
               (hpair 0 4 (by decide)).resolve_left h0,
               (hpair 0 5 (by decide)).resolve_left h0⟩)

abbrev Side {I : Type*} (len : I → Nat) := Σ i, Fin (len i)
abbrev Good {I : Type*} (len : I → Nat) := {i // len i = 6}
abbrev Bad {I : Type*} (len : I → Nat) := {i // len i ≠ 6}
def goodSide {I : Type*} {len : I → Nat} (i : Good len) (x : Fin 6) : Side len :=
  ⟨i.val, Fin.cast i.property.symm x⟩

theorem opposite_or_density {I : Type*} [Fintype I] (len : I → Nat)
    (mate : Side len → Side len) (hm : Function.Involutive mate) :
    letI := Classical.decEq I
    (∃ i : Good len, Pattern (fun x => len (mate (goodSide i x)).1 = 6)) ∨
    2 * Fintype.card (Good len) ≤ ∑ j : Bad len, len j.val := by
  classical
  by_cases h : ∃ i : Good len, Pattern (fun x => len (mate (goodSide i x)).1 = 6)
  · exact .inl h
  right
  have pair (i : Good len) :
      ∃ x y : Fin 6, x ≠ y ∧ len (mate (goodSide i x)).1 ≠ 6 ∧
        len (mate (goodSide i y)).1 ≠ 6 :=
    (pattern_or_two_bad _).resolve_left (fun h' => h ⟨i,h'⟩)
  choose x y hxy hx hy using pair
  let pos (i : Good len) (k : Fin 2) := if k = 0 then x i else y i
  have hpos (i : Good len) : Function.Injective (pos i) := by
    intro j k h'
    fin_cases j <;> fin_cases k <;> simp_all [pos, eq_comm]
  have hbad (i : Good len) (k : Fin 2) : len (mate (goodSide i (pos i k))).1 ≠ 6 := by
    fin_cases k
    · simpa [pos] using hx i
    · simpa [pos] using hy i
  let f (u : Good len × Fin 2) : Σ i : Bad len, Fin (len i.val) :=
    ⟨⟨_, hbad u.1 u.2⟩, (mate (goodSide u.1 (pos u.1 u.2))).2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h'
    have hh := hm.injective (congrArg (fun z : Σ i : Bad len, Fin (len i.val) =>
      (⟨z.1.val,z.2⟩ : Side len)) h')
    have hi : i = k := Subtype.ext (congrArg Sigma.fst hh)
    subst k
    have hk : pos i j = pos i l := by
      exact Fin.ext (congrArg (fun z : Side len => z.2.val) hh)
    obtain rfl := hpos i hk
    rfl
  simpa [Fintype.card_prod,Fintype.card_sigma, Nat.mul_comm] using
    Fintype.card_le_of_injective f inj

theorem involution_of_two_sides {S : Type*} (shares : S → S → Prop)
    (sym : ∀ {a b}, shares a b → shares b a)
    (exactly : ∀ s, ∃ t, (t ≠ s ∧ shares s t) ∧
      ∀ q, (q ≠ s ∧ shares s q) → q = t) :
    ∃ mate : S → S, Function.Involutive mate ∧
      ∀ s, mate s ≠ s ∧ shares s (mate s) := by
  classical
  choose mate hm hu using exactly
  refine ⟨mate,?_,hm⟩
  intro s
  exact (hu (mate s) s ⟨Ne.symm (hm s).1,sym (hm s).2⟩).symm

#print axioms involution_of_two_sides
#print axioms pattern_or_two_bad
#print axioms opposite_or_density
end HexDensity
namespace HexDensity

theorem six_minimum_budget {I : Type*} [Fintype I] (len : I → Nat)
    (lower : ∀ i, 6 ≤ len i) (n chi : Int)
    (incidences : (∑ i : I, (len i : Int)) = 3*n)
    (euler : 2*(Fintype.card I : Int) = n + 2*chi) :
    letI := Classical.decEq I
    2 * Fintype.card (Good len) ≤ ∑ j : Bad len, len j.val →
    n ≤ 56 * max 0 (-chi) := by
  classical
  intro bound
  let eqv := Equiv.sumCompl (fun i => len i = 6)
  have cards := Fintype.card_congr eqv
  rw [Fintype.card_sum] at cards
  have ways : (∑ i : I, (len i : Int)) =
      (∑ i : Good len, (len i.val : Int)) +
      (∑ j : Bad len, (len j.val : Int)) := by
    simpa [eqv, Fintype.sum_sum_type] using
      (Equiv.sum_comp eqv (fun i => (len i : Int))).symm
  have sumgood : (∑ i : Good len, (len i.val : Int)) =
      6*(Fintype.card (Good len) : Int) := by
    have e : ∀ i : Good len, (len i.val : Int) = 6 := by
      intro i
      exact_mod_cast i.property
    simp [e, mul_comm]
  have budget : 56*(Fintype.card (Bad len) : Int) ≤ 8 * ∑ j : Bad len, (len j.val : Int) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ : Bad len, (56 : Int) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have h1 := lower j.val
        have h2 := j.property
        omega
  have bnd : (2*(Fintype.card (Good len) : Int)) ≤ ∑ j : Bad len, (len j.val : Int) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] using (Int.ofNat_le.mpr bound)
  have ic : (Fintype.card (Good len) : Int) + (Fintype.card (Bad len) : Int) =
    (Fintype.card I : Int) := by exact_mod_cast cards
  have max1 : -chi ≤ max 0 (-chi) := le_max_right _ _
  omega
#print axioms six_minimum_budget
end HexDensity
