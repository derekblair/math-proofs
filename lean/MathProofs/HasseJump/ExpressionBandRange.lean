import MathProofs.HasseJump.ExpressionBandTime
import MathProofs.HasseJump.ExpressionBandSize
import MathProofs.HasseJump.ExpressionChainWriter

/-! # Which numberings make the sweep cheap?

Deleting repeated profiles never increases the spread. In particular,
a chain of consecutive antichain layers has spread at most one after
the deletion, independently of the sizes and number of its layers.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param
open Slots.Syntax (Within)
open Profiles (quotient project embed)

variable (p : Poset)

theorem embed_lt (i j : Fin (quotient p).code.N) (h : i.val < j.val) :
    (embed p i).val < (embed p j).val := by
  have sorted : (Profiles.roots p).Pairwise (· < ·) := by
    unfold Profiles.roots
    exact (List.pairwise_lt_range (n := p.code.N)).filter _
  change (Profiles.roots p).getD i.val 0 < (Profiles.roots p).getD j.val 0
  rw [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ j.isLt]
  exact List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt h

private theorem shrink (i j : Fin (quotient p).code.N) :
    i.val - j.val ≤ (embed p i).val - (embed p j).val := by
  have aux (d : ℕ) (a : Fin (quotient p).code.N) (ha : a.val = j.val + d) :
      d ≤ (embed p a).val - (embed p j).val := by
    induction d generalizing a with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      let z : Fin (quotient p).code.N := ⟨j.val+d,by omega⟩
      have hz : z.val = j.val + d := rfl
      have prev := ih z hz
      have step := embed_lt p z a (by omega)
      have start : (embed p j).val ≤ (embed p z).val := by
        by_cases zero : d = 0
        · have eq : z = j := Fin.ext (by omega)
          rw [eq]
        · exact (embed_lt p j z (by omega)).le
      omega
  by_cases le : i.val ≤ j.val
  · omega
  exact aux (i.val - j.val) i (by omega)

theorem band_le_spread : band p ≤ spread p := by
  apply (spread_le_iff (quotient p) _).mpr
  intro x y h
  have arc : Covers p.code.rel (embed p x) (embed p y) := by
    apply (Profiles.covers_iff p _ _).mp
    rwa [Profiles.project_embed,Profiles.project_embed]
  have e := (spread_le_iff p _).mp le_rfl _ _ arc
  have xy := shrink p x y
  have yx := shrink p y x
  omega

theorem layers_band (ordered : ∀ x y : Fin p.code.N, x.val < y.val →
    project p x = project p y ∨ p.code.rel x y) : band p ≤ 1 := by
  have up (i j : Fin (quotient p).code.N) (lt : i.val < j.val) :
      (quotient p).code.rel i j := by
    rcases ordered _ _ (embed_lt p i j lt) with eq | e
    · rw [Profiles.project_embed,Profiles.project_embed] at eq
      exact (lt.ne (congrArg Fin.val eq)).elim
    · exact e
  apply (spread_le_iff (quotient p) _).mpr
  intro x y h
  have : IsStrictOrder _ (quotient p).code.rel := (quotient p).isPoset
  have le : x.val ≤ y.val := by
    by_contra bad
    exact irrefl_of (quotient p).code.rel x
      (trans_of (quotient p).code.rel h.1 (up y x (by omega)))
  refine ⟨by omega,?_⟩
  by_contra bad
  let z : Fin (quotient p).code.N := ⟨x.val+1,by omega⟩
  have hz : z.val = x.val+1 := rfl
  exact h.2 z (up x z (by omega)) (up z y (by omega))

theorem chain_band (n : ℕ) : band (Parts.chain n) ≤ 1 :=
  layers_band (Parts.chain n) fun x y h => Or.inr ((Parts.chain_rel x y).mpr h)

variable {M : CostModel} {d : Bool} {A : Poset → Prop} {B : Type} [Code B] {f : Poset → B}

theorem family_time (h : Within M budget f) (g : ℕ → ℕ)
    (control : ∀ q, A q → band q ≤ g (Profiles.width d q)) :
    ∃ t, M.Runs f t ∧ Parts.ByPalette d A (fun q => t q + csize (f q)) := by
  obtain ⟨t,run,b,e,bound⟩ := fpt h
  exact ⟨t,run,fun k => Param.sup b (g k),e,fun q hq =>
    (bound q).trans (Nat.mul_le_mul_right _ (Param.le_sup b (control q hq)))⟩

theorem chain_separation (M : CostModel) (d : Bool) :
    let chains := fun p => ∃ n, p = Parts.chain n
    (¬ Parts.Writer treeModel d chains) ∧
    ∃ t, M.Runs report t ∧ Parts.ByPalette d chains (fun q => t q + csize (report q)) := by
  refine ⟨Parts.no_chain_writer d,family_time (report_time M).1 (fun _ => 1) ?_⟩
  rintro _ ⟨n,rfl⟩
  exact chain_band n

end HasseJump.Clique.Search.Band
