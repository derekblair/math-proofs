import SparseWordSelection
import EnrichedSelectionBridge
import ResidueDichotomy

namespace NfaHalfDegreeGap
open GlobalGapWords GlobalGapShortening BufferedGrowth EnrichedSupportTags
open NfaSparseWordSelection NfaResidueDichotomy
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]

private theorem le_ramsey (M : Type*) [Fintype M] [Nonempty M] (h : ℕ) :
    h≤ramsey M h := by
  have hq : 1≤Fintype.card M := Fintype.card_pos
  have he : h ≤ Fintype.card M * (h-1)+1 := by
    have hh := Nat.mul_le_mul_right (h-1) hq
    simp only [Nat.one_mul] at hh
    omega
  have htwo : ∀ n : ℕ, n≤2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^n := by positivity
      omega
  unfold ramsey RamseyPairs.bound
  exact ((htwo h).trans (Nat.pow_le_pow_right (by decide) he)).trans
    (Nat.pow_le_pow_left (by omega) _)

set_option maxHeartbeats 1600000 in
/-- For a trimmed ordinary NFA with uniformly polynomial ambiguity of degree
at most d+1, each exact length residue is either uniformly at the top degree
or eventually has a positive witness of cost O(n^d sqrt n) at every length.
Empty residues satisfy the top alternative vacuously. -/
theorem trimmed
    (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t≤1)
    (I F : Finset Q) (d C : ℕ)
    (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^(d+1))
    (hacc : ∀ p, ∃ s∈I, ∃ u, 0 < word δ u s p)
    (hexit : ∀ p, ∃ t∈F, ∃ z, 0 < word δ z p t) :
    ∃ p H budget : ℕ, 0<p ∧ 0<budget ∧ ∀ residue : ℕ,
      (∀ w : List A, H≤w.length → w.length ≡ residue [MOD p] →
        0<score δ I F w → w.length^(d+1) ≤ score δ I F w * budget) ∨
      (∃ N : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, N≤n → n ≡ residue [MOD p] →
        ∃ v : List A, v.length=n ∧ 0<score δ I F v ∧
          (score δ I F v : ℝ) ≤ B*(n:ℝ)^d*Real.sqrt n) := by
  obtain ⟨p,hp,transfer⟩ := of_family_constructor δ I F (d+1) (by omega)
  let _ : NeZero p := ⟨hp.ne'⟩
  let M := Tag Q p
  let h := max (d+1) 3
  let W := windowFactor A M
  let R := ramsey M h
  let H := max (2*(d+1)) R * W
  let S := ((Fintype.card Q-1).choose (d+1) * R.choose (d+1) * (d+1).factorial) *
      (2*W)^(d+1)
  let B := max 1 S
  have hdR : d+1≤R := (le_max_left _ _).trans (le_ramsey M h)
  refine ⟨p,H,B,hp,(le_max_left 1 S),?_⟩
  apply transfer H B
  intro w hw hpos hs
  have hsmall : score δ I F w *
      ((Fintype.card Q-1).choose (d+1) * R.choose (d+1) * (d+1).factorial) *
      (2*W)^(d+1) < w.length^(d+1) := by
    have hb := Nat.mul_le_mul_left (score δ I F w) (le_max_right 1 S)
    have hb' : score δ I F w *
        ((Fintype.card Q-1).choose (d+1) * R.choose (d+1) * (d+1).factorial) *
        (2*W)^(d+1) ≤ score δ I F w * B := by
      change score δ I F w * S ≤ score δ I F w * B at hb
      rw [Nat.mul_assoc]
      exact hb
    exact hb'.trans_lt hs
  obtain ⟨marks, selected, pool, V, hpool, hord, hkey, hgap, hcross⟩ :=
    from_sparse_word δ hBool I F w (enriched δ p) (enriched_append δ p) (d+1) h
      hdR hw hsmall
  obtain ⟨l,b,v,r,hb,hTag,hCost⟩ := EnrichedSelectionBridge.extract_growth δ hBool I F p w
    (le_max_left _ _) (le_max_right _ _) C hglobal hacc hexit marks selected pool V
    hpool hord hkey hgap hcross
  let family := fun D : ℕ => literal l b v r (fun _ : Fin ((D-1)+1) => (D-1)+2)
  refine ⟨C*(K l b v r (d+1))^(d+1)*(d+1),family,?_⟩
  intro D hD
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D≠0)
  simp only [family,Nat.succ_sub_one]
  refine ⟨high_literal_quadratic l b v r (n+1) hb,?_,?_,hCost n⟩
  · exact ((equal_enriched_iff δ p _ _).mp (hTag n)).2
  · obtain ⟨i,hi,j,hj,hij⟩ := (score_pos_iff δ I F w).mp hpos
    exact (score_pos_iff δ I F _).mpr ⟨i,hi,j,hj,
      (equal_enriched_preserves_support δ p _ _ (hTag n) i j).mpr hij⟩

#print axioms trimmed
end NfaHalfDegreeGap
