import MathProofs.Kirkman27.Design
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Kirkman27

open Equiv Function

/-- A nonidentity point permutation of exponent thirteen preserving
the resolution. Even the order of the induced role permutation will
be deduced from the pair colouring. -/
structure Action (D : Design) where
  σ : Perm Point
  τ : Perm Role
  order : σ ^ 13 = 1
  moves : ∃ x, σ x ≠ x
  preserves : ∀ x y, x ≠ y → D.role (σ x) (σ y) = τ (D.role x y)

namespace Action

variable {D : Design} (A : Action D)

theorem power (k : Nat) {x y : Point} (h : x ≠ y) :
    D.role ((A.σ^k) x) ((A.σ^k) y) = (A.τ^k) (D.role x y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,
      A.preserves _ _ ((A.σ^k).injective.ne h),ih]

theorem cycle {X : Type} {σ : Perm X} (e : σ^13 = 1) {x : X} (h : σ x ≠ x)
    {i j : Nat} (hi : i < 13) (hj : j < 13) (eq : (σ^i) x = (σ^j) x) : i = j := by
  have p : IsPeriodicPt σ 13 x := by
    change (⇑σ)^[13] x = x
    rw [← Perm.coe_pow,e]
    rfl
  have m : minimalPeriod σ x = 13 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp
      (isPeriodicPt_iff_minimalPeriod_dvd.mp p)).resolve_left
        fun f => h (minimalPeriod_eq_one_iff_isFixedPt.mp f)
  rw [Perm.coe_pow,Perm.coe_pow] at eq
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := σ) (x := x)
    (by rw [m]; exact hi) (by rw [m]; exact hj)).mp eq

theorem powFixed {X : Type} {σ : Perm X} {x : X} (hx : σ x = x) (k : Nat) : (σ^k) x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Perm.mul_apply,ih,hx]

theorem roleOrder : A.τ^13 = 1 := by
  ext c
  obtain ⟨a,_,ha,_,_,p⟩ := D.partners 0 c
  have v := A.power 13 ha
  rw [A.order,Perm.one_apply,Perm.one_apply,((p a).mpr (.inl rfl)).2] at v
  exact congrArg Fin.val v.symm

theorem roleMoves {o : Point} (ho : A.σ o = o) : ∃ c, A.τ c ≠ c := by
  obtain ⟨x,hx⟩ := A.moves
  have hn : o ≠ x := fun e => hx (e ▸ ho)
  let c := D.role o x
  refine ⟨c,fun hc => ?_⟩
  obtain ⟨a,b,_,_,_,p⟩ := D.partners o c
  have f (k : Nat) : (A.σ^k) x = a ∨ (A.σ^k) x = b := by
    have v := A.power k hn
    rw [powFixed ho] at v
    have ne := (A.σ^k).injective.ne hn.symm
    rw [powFixed ho] at ne
    exact (p _).mp ⟨ne,v.trans (powFixed hc k)⟩
  have g {i j : Nat} (hi : i < 13) (hj : j < 13) (ne : i ≠ j) :
      (A.σ^i) x ≠ (A.σ^j) x := fun e => ne (cycle A.order hx hi hj e)
  have a01 := g (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have a02 := g (i := 0) (j := 2) (by decide) (by decide) (by decide)
  have a12 := g (i := 1) (j := 2) (by decide) (by decide) (by decide)
  rcases f 0 with h|h <;> rcases f 1 with j|j <;> rcases f 2 with k|k <;> grind

theorem periodic (k : Nat) : A.σ^(k%13) = A.σ^k := by
  calc
    _ = A.σ^(k%13) * (A.σ^13)^(k/13) := by rw [A.order,one_pow,mul_one]
    _ = A.σ^k := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

include A in
theorem chart : Nonempty (Chart D) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨o,ho⟩ := Perm.exists_fixed_point_of_prime (p := 13) (n := 1)
    (σ := A.σ) (by rw [show Fintype.card Point = 27 by exact Fintype.card_fin _]; decide) (by simpa using A.order)
  obtain ⟨c,hc⟩ := A.roleMoves ho
  obtain ⟨a,b,ha,hb,ab,p⟩ := D.partners o c
  let root (i : Nat) := if i < 13 then a else b
  let pt (i : Nat) := if i = 26 then o else (A.σ^(i%13)) (root i)
  let cl (k : Nat) := (A.τ^k) c
  have hpt (i : Nat) (hi : i < 26) : pt i = (A.σ^(i%13)) (root i) := by
    simp [pt,show i ≠ 26 by omega]
  have hr (i : Nat) : root i ≠ o ∧ D.role o (root i) = c :=
    (p _).mpr (by unfold root; split <;> simp)
  have origin (i : Nat) (hi : i < 26) : pt i ≠ o := by
    rw [hpt i hi]
    have e := (A.σ^(i%13)).injective.ne (hr i).1
    rwa [powFixed ho] at e
  have incident (i : Nat) (hi : i < 26) : D.role o (pt i) = cl (i%13) := by
    rw [hpt i hi]
    have e := A.power (i%13) (hr i).1.symm
    rwa [powFixed ho,(hr i).2] at e
  have inj (i j : Nat) (hi : i < 27) (hj : j < 27) (eq : pt i = pt j) : i = j := by
    by_cases ei : i = 26
    · subst i
      exact Classical.byContradiction fun ne => origin j (by omega) (by rw [← eq]; simp [pt])
    by_cases ej : j = 26
    · subst j
      exact False.elim (origin i (by omega) (by rw [eq]; simp [pt]))
    have e : i%13 = j%13 := cycle A.roleOrder hc (by omega) (by omega)
      (by change cl _ = cl _; rw [← incident i (by omega),← incident j (by omega),eq])
    rw [hpt i (by omega),hpt j (by omega),e] at eq
    have same := (A.σ^(j%13)).injective eq
    unfold root at same
    split at same <;> split at same <;> first | contradiction | exact False.elim (ab same.symm) | omega
  have move (i k : Nat) (hi : i < 26) :
      pt (13*(i/13)+(i+k)%13) = (A.σ^k) (pt i) := by
    have r : root (13*(i/13)+(i+k)%13) = root i := by unfold root; split <;> split <;> first | rfl | omega
    rw [hpt _ (by omega),hpt i hi,r,show (13*(i/13)+(i+k)%13)%13 = (i+k)%13 by omega,
      A.periodic,A.periodic,Nat.add_comm,pow_add,Perm.mul_apply]
  refine ⟨pt,cl,inj,?_,?_,fun _ _ i j e => cycle A.roleOrder hc i j e,?_,?_⟩
  · intro x
    have q : Injective (fun i : Point => pt i.val) := fun i j e => Fin.ext (inj _ _ i.isLt j.isLt e)
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective q x
    exact ⟨i.val,i.isLt,hi⟩
  · intro d
    have q : Injective (fun i : Role => cl i.val) :=
      fun i j e => Fin.ext (cycle A.roleOrder hc i.isLt j.isLt e)
    obtain ⟨i,hi⟩ := Finite.surjective_of_injective q d
    exact ⟨i.val,i.isLt,hi.symm⟩
  · intro i hi
    have : pt 26 = o := by simp [pt]
    rw [this,incident i hi]
  · intro k x y _ hx hy ne
    have diff : pt x ≠ pt y := fun e => ne (inj _ _ (by omega) (by omega) e)
    rw [move x k hx,move y k hy,A.power _ diff]
    simp [cl]

end Action
end Kirkman27
