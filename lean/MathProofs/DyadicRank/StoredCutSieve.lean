import MathProofs.DyadicRank.StoredCutPool
import MathProofs.DyadicRank.StoredJetSieve

/-! The collision recursion increases a middle coordinate's tree
price at most by doubling and adding one. No sharing between
different terminal calls is assumed. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {I K V : Type} [CommRing K] {p a h L : ℕ}

def grow : ℕ → ℕ → ℕ
  | 0, b => b
  | j+1, b => grow j (b+b+1)

theorem grow_mono (p : ℕ) : Monotone (grow p) := by
  induction p with
  | zero => exact fun _ _ h => h
  | succ p ih =>
    intro a b hab
    rw [grow,grow]
    exact ih (by omega)

theorem grow_start (p a : ℕ) : a ≤ grow p a := by
  induction p generalizing a with
  | zero => exact le_rfl
  | succ p ih => exact (show a ≤ a+a+1 by omega).trans (ih _)

def multiplier : ℕ → ℕ
  | 0 => 1
  | j+1 => (j+1)*multiplier j+(j+4)

theorem combine_cost (L j : ℕ) :
    (L+1)*multiplier j + (1+(1+j*((L+1)*multiplier j+1))+1)+1 ≤
      (L+1)*multiplier (j+1) := by
  have ha : j+4 ≤ (L+1)*(j+4) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [multiplier]
  calc
    _ = (L+1)*((j+1)*multiplier j)+(j+4) := by ring
    _ ≤ (L+1)*((j+1)*multiplier j)+(L+1)*(j+4) := Nat.add_le_add_left ha _
    _ = _ := by ring

theorem eliminate (w : Fin p → V → Scalar I K) (F : List (V → Scalar I K) → Scalar I K)
    (hw : ∀ i x, Can ∅ a (w i x)) (hg : grow p a ≤ h)
    (hf : ∀ zs, zs.length ≤ p → (∀ z ∈ zs, ∀ x, Can ∅ h (z x)) → Can ∅ L (F zs)) :
    Can ∅ ((L+1)*multiplier p) (StoredJet.eliminate p w F) := by
  induction p generalizing a F with
  | zero =>
    rw [StoredJet.eliminate,multiplier,mul_one]
    exact (hf [] le_rfl (by simp)).raise (Nat.le_succ _)
  | succ j ih =>
    have ha := (grow_start (j+1) a).trans hg
    rw [grow] at hg
    have head := ih (a := a) (fun i => w i.succ) (fun zs => F (w 0 :: zs))
      (fun i => hw i.succ) ((grow_mono j (show a ≤ a+a+1 by omega)).trans hg) (by
        intro zs hl hz
        refine hf _ (by simpa using hl) ?_
        intro z hm x
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (hw 0 x).raise ha
        exact hz z hm x)
    have tail (i : Fin j) : Can ∅ ((L+1)*multiplier j)
        (StoredJet.eliminate j (mergeRole w i) F) := by
      refine ih (a := a+a+1) (mergeRole w i) F ?_ hg (fun zs hl => hf zs (by omega))
      intro k x
      by_cases he : i = k
      · rw [mergeRole,ite_eq_left he]
        exact (hw 0 x).mul (hw k.succ x)
      · rw [mergeRole,ite_eq_right he,one_mul]
        exact (hw k.succ x).raise (by omega)
    have hm := total univ (fun i => StoredJet.eliminate j (mergeRole w i) F) (fun i _ => tail i)
    rw [card_univ,Fintype.card_fin] at hm
    rw [StoredJet.eliminate]
    exact (head.sub hm).raise (combine_cost L j)

end DyadicRank.StoredCut
