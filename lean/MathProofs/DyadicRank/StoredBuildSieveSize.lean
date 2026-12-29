import MathProofs.DyadicRank.StoredBuildSieve

/-! The block additions count the zero initializer, one addition per
merged branch, two gates for negation and the final addition. The same
multiplier as in the existence bound suffices for the emitted blocks. -/
namespace DyadicRank.StoredBuild
open Tape Tape.Formula Tape.Ram
open StoredChain (Inputs)
open StoredCut (grow grow_start grow_mono multiplier combine_cost)
variable {I V : Type} {j a h L : ℕ}

theorem sieveSum_spec (f : Fin j → Block I) (hf : ∀ i, (f i).Simple ∧ (f i).cost ≤ L)
    (xs : List (Fin j)) :
    (sieveSum f xs).Simple ∧ (sieveSum f xs).cost ≤ 1+xs.length*(L+1) := by
  induction xs with
  | nil => exact ⟨True.intro,by simp [sieveSum,Block.cost]⟩
  | cons i xs ih =>
    refine ⟨⟨ih.1,(hf i).1⟩,?_⟩
    rw [sieveSum,Block.cost,List.length_cons,Nat.succ_mul]
    have hl := (hf i).2
    have hs := ih.2
    omega

theorem sieve_spec (j : ℕ) (w : Inputs V I j) (F : List (V → Formula I) → Block I)
    (hw : ∀ i x, SimpleFormula (w i x) ∧ (w i x).size ≤ a) (hg : grow j a ≤ h)
    (hf : ∀ zs, zs.length ≤ j → (∀ z ∈ zs, ∀ x, SimpleFormula (z x) ∧ (z x).size ≤ h) →
      (F zs).Simple ∧ (F zs).cost ≤ L) :
    (sieve j w F).Simple ∧ (sieve j w F).cost ≤ (L+1)*multiplier j := by
  induction j generalizing a F with
  | zero =>
    obtain ⟨hs,hc⟩ := hf [] le_rfl (by simp)
    rw [sieve,multiplier,mul_one]
    exact ⟨hs,hc.trans (Nat.le_succ _)⟩
  | succ j ih =>
    have ha := (grow_start (j+1) a).trans hg
    rw [grow] at hg
    have head := ih (a := a) (fun i => w i.succ) (fun zs => F (w 0 :: zs))
      (fun i => hw i.succ) ((grow_mono j (show a ≤ a+a+1 by omega)).trans hg) (by
        intro zs hl hz
        refine hf _ (by simpa using hl) ?_
        intro z hm x
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨(hw 0 x).1,(hw 0 x).2.trans ha⟩
        exact hz z hm x)
    have tail (i : Fin j) :
        (sieve j (combine w i) F).Simple ∧
          (sieve j (combine w i) F).cost ≤ (L+1)*multiplier j := by
      refine ih (a := a+a+1) (combine w i) F ?_ hg (fun zs hl => hf zs (by omega))
      intro k x
      obtain ⟨hs,hs'⟩ := hw k.succ x
      rw [combine]
      split
      · exact ⟨⟨(hw 0 x).1,hs⟩,Nat.succ_le_succ (Nat.add_le_add (hw 0 x).2 hs')⟩
      · exact ⟨hs,hs'.trans (by omega)⟩
    obtain ⟨hm,ht⟩ := sieveSum_spec (fun i => sieve j (combine w i) F) tail (List.finRange j)
    rw [List.length_finRange] at ht
    rw [sieve]
    refine ⟨⟨head.1,hm⟩,?_⟩
    simp only [Block.cost]
    have hc := head.2
    have he := combine_cost L j
    omega

end DyadicRank.StoredBuild
