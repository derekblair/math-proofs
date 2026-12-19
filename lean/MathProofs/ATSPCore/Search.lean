import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A deletion search with a proved bound on the number of recursive calls.
The search stops at the first certificate. The count includes all siblings. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V : Type} (bad : Finset V → Finset V)

def search : ℕ → Finset V → Option (Finset V)
  | 0, S => if bad S = ∅ then some S else none
  | m+1, S => if bad S = ∅ then some S else
      (bad S).toList.findSome? (fun x => search m (S.erase x))

def nodes : ℕ → Finset V → ℕ
  | 0, _ => 1
  | m+1, S => 1 + ∑ x ∈ bad S, nodes m (S.erase x)

theorem node_bound {b : ℕ} (hb : 1 ≤ b) (h : ∀ S, (bad S).card ≤ b)
    (m : ℕ) (S : Finset V) : nodes bad m S ≤ (m+1) * b^m := by
  induction m generalizing S with
  | zero => simp [nodes]
  | succ m ih =>
    rw [nodes]
    have he : (∑ x ∈ bad S, nodes bad m (S.erase x)) ≤ (bad S).card * ((m+1)*b^m) := by
      simpa using sum_le_sum (s := bad S) (f := fun x => nodes bad m (S.erase x))
        (g := fun _ => (m+1)*b^m) (fun x _ => ih _)
    calc
      _ ≤ b^(m+1) + b * ((m+1)*b^m) := Nat.add_le_add (Nat.one_le_pow _ _ hb)
        (he.trans (Nat.mul_le_mul_right _ (h S)))
      _ = _ := by ring

variable {bad} {good : Finset V → Prop}

def Fits (good : Finset V → Prop) (S : Finset V) (m : ℕ) (U : Finset V) :=
  U ⊆ S ∧ S.card ≤ U.card + m ∧ good U

structure Obstructions (good : Finset V → Prop) (bad : Finset V → Finset V) : Prop where
  detect : ∀ S, bad S = ∅ ↔ good S
  inside : ∀ S, bad S ⊆ S
  hit : ∀ S, bad S ≠ ∅ → ∀ U, U ⊆ S → good U → ∃ v ∈ bad S, v ∉ U

theorem found (h : Obstructions good bad) {U S : Finset V} {m : ℕ}
    (he : search bad m S = some U) : Fits good S m U := by
  induction m generalizing S with
  | zero =>
    rw [search] at he
    split at he
    next hb =>
      obtain rfl := Option.some.inj he
      exact ⟨Subset.rfl,le_rfl,(h.detect _).mp hb⟩
    contradiction
  | succ m ih =>
    rw [search] at he
    split at he
    next hb =>
      obtain rfl := Option.some.inj he
      exact ⟨Subset.rfl,by omega,(h.detect _).mp hb⟩
    obtain ⟨x,hx,ex⟩ := List.exists_of_findSome?_eq_some he
    obtain ⟨sub,hc,hg⟩ := ih ex
    have := card_erase_add_one (h.inside S (mem_toList.mp hx))
    exact ⟨sub.trans (erase_subset _ _),by omega,hg⟩

theorem rejected (h : Obstructions good bad) {S : Finset V} {m : ℕ} :
    search bad m S = none ↔ ¬ ∃ U, Fits good S m U := by
  constructor
  · rintro he ⟨U,hs,hc,hg⟩
    induction m generalizing S with
    | zero =>
      have e := eq_of_subset_of_card_le hs (by omega)
      subst S
      simp [search,(h.detect _).mpr hg] at he
    | succ m ih =>
      rw [search] at he
      split at he
      · contradiction
      next hb =>
        obtain ⟨v,hv,hn⟩ := h.hit S hb U hs hg
        have := card_erase_add_one (h.inside S hv)
        have sub : U ⊆ S.erase v := fun x hx =>
          mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hn,hs hx⟩
        exact ih (S := S.erase v) (List.findSome?_eq_none_iff.mp he v (mem_toList.mpr hv))
          sub (by omega)
  · intro hn
    cases he : search bad m S with
    | none => rfl
    | some U => exact False.elim (hn ⟨U,found h he⟩)

end ATSPCore
