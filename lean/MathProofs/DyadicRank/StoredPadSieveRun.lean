import MathProofs.DyadicRank.StoredPadSieve

/-! Carry the row bound and semantics together. This only demands
correctness of the leaf program on lists that can fit in the tape. -/
noncomputable section
namespace DyadicRank.StoredPad
open Tape (Formula)
open Tape.Formula (combine value)
open StoredJet (Program Site eliminate)
open StoredChain (Inputs)
open StoredCut (grow grow_mono grow_start multiplier)
variable {n p h a L : ℕ} {R : Type} [CommRing R]

set_option maxHeartbeats 1500000 in
theorem build_spec (v : Site n p → R) (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p) (G : List (Fin n → R) → R)
    (hw : ∀ i x, Small a (w i x)) (hg : grow j a ≤ h)
    (hf : ∀ zs, zs.length ≤ j → (∀ z ∈ zs, ∀ x, Small h (z x)) →
      Works (F zs) v (G (zs.map fun z x => value v (z x))) L) :
    Works (build j w F) v (eliminate j (fun i x => value v (w i x)) G) ((L+1)*multiplier j) := by
  induction j generalizing a F G with
  | zero =>
    rw [build,eliminate,multiplier,mul_one]
    exact (hf [] le_rfl (by simp)).raise (Nat.le_succ L)
  | succ j ih =>
    have ha := (grow_start (j+1) a).trans hg
    rw [grow] at hg
    have top := ih (a := a) (fun i => w i.succ) (fun zs => F (w 0 :: zs))
      (fun zs => G ((fun x => value v (w 0 x)) :: zs)) (fun i => hw i.succ)
      ((grow_mono j (show a ≤ a+a+1 by omega)).trans hg) (by
        intro zs hl hz
        refine hf (w 0 :: zs) (Nat.succ_le_succ hl) ?_
        intro z hm x
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨(hw 0 x).1,(hw 0 x).2.trans ha⟩
        · exact hz z hm x)
    let u := fun i x => value v (w i x)
    let f := fun i => build j (combine w i) F
    let g := fun i => eliminate j (mergeRole u i) G
    have tail (i : Fin j) : Works (f i) v (g i) ((L+1)*multiplier j) := by
      unfold f g u
      rw [← StoredBuild.sieve_merge v w i]
      refine ih (a := a+a+1) (combine w i) F G ?_ hg (fun zs hl => hf zs (by omega))
      intro k x
      obtain ⟨hs,hc⟩ := hw k.succ x
      rw [combine]
      split
      · exact ⟨⟨(hw 0 x).1,hs⟩,Nat.succ_le_succ (Nat.add_le_add (hw 0 x).2 hc)⟩
      · exact ⟨hs,hc.trans (by omega)⟩
    have rest := acc_spec f g tail
    rw [build,eliminate,sub_eq_add_neg]
    have hc := plus_fits top.2 (minus_fits rest.2)
    refine Works.raise ⟨plus_eq top.1 (minus_eq rest.1),hc⟩ ?_
    have := StoredCut.combine_cost L j
    omega

end DyadicRank.StoredPad
