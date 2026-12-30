import MathProofs.HasseJump.ExpressionSaturateGuard

/-! # A fixed pentagon and an arbitrarily long tail

Start with the natural chain, removing only comparisons (1,2) and
(1,3). The edges incident to 0 or 1 are short in this numbering.
Every vertex is distinguished by its order profile.
-/

namespace HasseJump.Clique.Search.Saturated.Pentagon
open HasseTreedepth Param Frontier.Exact.Blocks
open Profiles (quotient project)
open Parts (part name)

def less (x y : ℕ) := x < y ∧ (x ≠ 1 ∨ 4 ≤ y)

instance lessDecidable (x y : ℕ) : Decidable (less x y) := by unfold less; infer_instance

def tail (n : ℕ) : Poset where
  code := ⟨n+5,fun x y => decide (less x.val y.val)⟩
  isPoset := by
    change IsStrictOrder (Fin (n+5)) (fun x y => decide (less x.val y.val) = true)
    simp only [decide_eq_true_eq]
    refine { irrefl := ?_, trans := ?_ }
    · intro x
      unfold less
      omega
    · intro x y z
      unfold less
      omega

variable (n : ℕ)

theorem rel (x y : Fin (n+5)) : (tail n).code.rel x y ↔ less x.val y.val := by
  change decide (less x.val y.val) = true ↔ _
  rw [decide_eq_true_eq]

theorem bounded (d : Bool) : Profiles.width d (tail n) ≤ 5 := by
  have b : Band.spread (tail n) ≤ 3 := by
    apply (Band.spread_le_iff _ _).mpr
    intro x y h
    have e := (rel n x y).mp h.1
    unfold less at e
    refine ⟨by omega,?_⟩
    by_contra bad
    have lt : y.val < n+5 := y.isLt
    let z : Fin (n+5) := ⟨y.val-1,by omega⟩
    have val : z.val = y.val-1 := rfl
    exact h.2 z ((rel n x z).mpr (by unfold less; omega)) ((rel n z y).mpr (by unfold less; omega))
  exact (Band.width_le _ d).trans (Nat.add_le_add_right ((Band.band_le_spread _).trans b) 2)

theorem distinct : Function.Injective (project (tail n)) := by
  intro x y eq
  have rows (z : Fin (n+5)) :
      (less x.val z.val ↔ less y.val z.val) ∧ (less z.val x.val ↔ less z.val y.val) := by
    have h := (Profiles.same_class (tail n) x y).mp eq z
    rw [← rel n x z,← rel n y z,← rel n z x,← rel n z y]
    simp [PosetCode.rel,h.1,h.2]
  have a := rows x
  have b := rows y
  have c := rows ⟨2,by omega⟩
  have e := rows ⟨3,by omega⟩
  simp only [less] at a b c e
  apply Fin.ext
  omega

theorem size : (quotient (tail n)).code.N = n+5 := by
  refine Nat.le_antisymm (Profiles.size_le _) ?_
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ (distinct n)

theorem whole : ∃ i < (tail n).code.N, part (tail n) i = tail n := by
  let p := tail n
  let z : Fin (n+5) := ⟨0,by omega⟩
  let i := label p z.val
  have all (x : Fin (n+5)) : label p x.val = i := by
    by_cases h : x.val = 0
    · rw [h] <;> rfl
    have e : p.code.rel z x := (rel n z x).mpr (by change less 0 x.val; unfold less; omega)
    exact (Parts.label_rel p e).symm
  have mem : members p i = List.range (n+5) := by
    apply List.filter_eq_self.mpr
    exact fun j hj => decide_eq_true (all ⟨j,List.mem_range.mp hj⟩)
  have len : (part p i).code.N = n+5 := by
    change (members p i).length = _
    rw [mem,List.length_range]
  have val (x : Fin (part p i).code.N) : (name p i x).val = x.val := by
    change (members p i).getD x.val 0 = x.val
    have lt : x.val < (List.range (n+5)).length := by rw [List.length_range,← len]; exact x.isLt
    rw [mem,List.getD_eq_getElem _ _ lt,List.getElem_range]
  refine ⟨i,label_lt p z,Poset.code_injective (PosetCode.toData_injective (Prod.ext len ?_))⟩
  let f := fun x y => decide (less x y)
  have a := rowsOf_eq_range (part p i).code.lt f (fun x y => by
    change f (name p i x).val (name p i y).val = _
    rw [val,val])
  have b := rowsOf_eq_range (tail n).code.lt f (fun _ _ => rfl)
  have eq := congrArg (fun m => (List.range m).map fun x => (List.range m).map (f x)) len
  exact a.trans (eq.trans b.symm)

end HasseJump.Clique.Search.Saturated.Pentagon
