import MathProofs.Sheehan.EightCutShort

/-!
# Forbidden completions on the unbounded shore

After any permutation preserving the four red pairs, the reference
completion is still odd. Five small lists of possible odd completions
suffice for the census. A split is zero if its artificial pairing occurs
as an actual two-cover on the short shore.
-/

namespace Sheehan.EightCutCensus

open Finset Multigraph EightCutParity EightCutCert FourCut
open scoped Classical

abbrev Relabelling := Equiv.Perm (Fin 8)

def rows (t : Fin 5) : List (Fin 105) :=
  match t.val with
  | 0 => [0]
  | 1 => [15,30]
  | 2 => [16,17,31,32]
  | 3 => [4,5,7,8]
  | _ => [19,20,21,34,35,36]

set_option maxRecDepth 4096 in
private theorem rows_force : ∀ (t : Fin 5) (r : Fin 256), rowBit r.val 0 = true →
    (rows t).any (fun j => rowBit r.val j.val) = true := by decide

noncomputable def oddY (m : EightCutParityData) (M : PerfMatch 8) : Bool :=
  decide (Odd (univ.filter fun μ : PerfMatch 8 =>
    PerfMatch.MatchConnected μ M ∧ m.xY μ = true).card)

private theorem odd_ref (m : EightCutParityData) : oddY m P_canon8 = true := by
  have hs : (univ.filter fun μ : PerfMatch 8 =>
      PerfMatch.MatchConnected μ P_canon8 ∧ m.xY μ = true) = {Q_canon8} := by
    ext μ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hc, hy⟩
      by_contra hn
      exact Bool.noConfusion (hy.symm.trans (m.hxY_filt μ hn hc))
    · rintro rfl
      exact ⟨PerfMatch.matchConnected_symm matchConnected_canon8, m.hxY_ref⟩
  unfold oddY
  rw [hs, card_singleton]
  exact decide_eq_true odd_one

theorem odd_row (m : EightCutParityData) (σ : Relabelling) (hσ : P_canon8.permute σ = P_canon8)
    (t : Fin 5) : ∃ j ∈ rows t, oddY m ((match105 j).permute σ) = true := by
  let x (μ : PerfMatch 8) := m.xY (μ.permute σ)
  let r : Fin 256 := ⟨_, packCoords_lt x⟩
  have hcoord (j : Fin 105) : oddY m ((match105 j).permute σ) = rowBit r.val j.val := by
    refine Eq.trans ?_ (profile_eq_rowBit x j)
    unfold oddY
    have hc : (univ.filter fun μ : PerfMatch 8 =>
        PerfMatch.MatchConnected μ (match105 j) ∧ x μ = true).card =
        (univ.filter fun ν : PerfMatch 8 =>
        PerfMatch.MatchConnected ν ((match105 j).permute σ) ∧ m.xY ν = true).card := by
      apply card_bij (fun μ _ => μ.permute σ)
      · intro μ hμ
        simp only [mem_filter, mem_univ, true_and, PerfMatch.matchConnected_permute_iff]
        exact (mem_filter.mp hμ).2
      · intro a _ b _ he
        simpa only [PerfMatch.permute_invol_symm] using congrArg (PerfMatch.permute σ.symm) he
      · intro ν hν
        have he : (ν.permute σ.symm).permute σ = ν := PerfMatch.permute_invol_symm σ.symm ν
        refine ⟨ν.permute σ.symm, mem_filter.mpr ⟨mem_univ _,?_,?_⟩, he⟩
        · apply (PerfMatch.matchConnected_permute_iff σ _ _).mp
          rw [he]
          exact (mem_filter.mp hν).2.1
        · unfold x
          rw [he]
          exact (mem_filter.mp hν).2.2
    rw [hc]
  have h0 := hcoord 0
  rw [show match105 0 = P_canon8 by decide, hσ, odd_ref] at h0
  obtain ⟨j, hj, hr⟩ := List.any_eq_true.mp (rows_force t r h0.symm)
  exact ⟨j,hj,(hcoord j).trans hr⟩

def pair (σ : Relabelling) (M : PerfMatch 8) (a : Fin 8) : Sym2 (Fin 8) :=
  s(σ a, σ (M.mate a))

def separate (M : PerfMatch 8) (a b : Fin 8) : Bool :=
  a != b && a != M.mate b

lemma separate_ne {M : PerfMatch 8} (σ : Relabelling) {a b : Fin 8}
    (h : separate M a b = true) : pair σ M a ≠ pair σ M b := by
  simp only [separate, Bool.and_eq_true, bne_iff_ne] at h
  intro he
  exact (Sym2.eq_iff.mp he).elim (fun t => h.1 (σ.injective t.1))
    (fun t => h.2 (σ.injective t.1))

lemma pair_mem (σ : Relabelling) (M : PerfMatch 8) (a : Fin 8) :
    pair σ M a ∈ (M.permute σ).pairs := by
  apply (PerfMatch.mem_pairs_iff _ _ _).mpr
  simp only [PerfMatch.permute, Equiv.symm_apply_apply]

def slots (M : PerfMatch 8) (a b : Fin 8) : Fin 4 → Fin 8 := ![a,M.mate a,b,M.mate b]

private lemma slots_inj {M : PerfMatch 8} {a b : Fin 8} (h : separate M a b = true) :
    Function.Injective (slots M a b) := by
  simp only [separate, Bool.and_eq_true, bne_iff_ne] at h
  have h1 : M.mate a ≠ b := fun e => h.2 ((M.invol a).symm.trans (congrArg M.mate e))
  have h2 : M.mate a ≠ M.mate b := fun e => h.1
    ((M.invol a).symm.trans ((congrArg M.mate e).trans (M.invol b)))
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [slots, h.1, h.2, h1, h2, Ne.symm h.1, Ne.symm h.2, Ne.symm h1,
      Ne.symm h2, M.ne_self, Ne.symm (M.ne_self _)]

/-- A two-cover with the same pairing as the two artificial edges forces
the opposite split to vanish, since a different pairing would splice. -/
lemma split_zero (m : EightCutParityData) (σ : Relabelling) (M : PerfMatch 8)
    (a b : Fin 8) (h : separate M a b = true)
    (hc : ∀ ι : Fin 4 ↪ Fin 8, (∀ i, ι i = σ (slots M a b i)) → m.twoCovX ι matchI = true) :
    m.yY (M.permute σ) (pair σ M a) (pair σ M b) = false := by
  let ι : Fin 4 ↪ Fin 8 := ⟨σ ∘ slots M a b, σ.injective.comp (slots_inj h)⟩
  have hm (i : Fin 4) : (M.permute σ).mate (ι i) = ι (matchI.mate i) := by
    change σ (M.mate (σ.symm (σ (slots M a b i)))) = σ (slots M a b (matchI.mate i))
    rw [Equiv.symm_apply_apply]
    fin_cases i
    · rfl
    · exact congrArg σ (M.invol a)
    · rfl
    · exact congrArg σ (M.invol b)
  have hp : matchI.pairs.image (Sym2.map ι) = {pair σ M a,pair σ M b} := by
    rw [show matchI.pairs = {s(0,1),s(2,3)} by decide, image_insert, image_singleton]
    rfl
  cases hy : m.yY (M.permute σ) (pair σ M a) (pair σ M b)
  · rfl
  · obtain ⟨μ,hμ,hcov⟩ := m.hyY_imp _ _ _ ι matchI hy hm hp
    exact Bool.noConfusion (hcov.symm.trans (m.htwoCov_excl ι matchI μ hμ.symm (hc ι (fun _ => rfl))))

/-- Three vanished splits with a common first edge contradict the odd
completion by the pair equations and the even sum of singleton parities. -/
theorem three_splits (m : EightCutParityData) {M : PerfMatch 8} (ho : oddY m M = true)
    {a b c d : Sym2 (Fin 8)} (ha : a ∈ M.pairs) (hb : b ∈ M.pairs)
    (hc : c ∈ M.pairs) (hd : d ∈ M.pairs) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : m.yY M a b = false) (h2 : m.yY M a c = false) (h3 : m.yY M a d = false) : False := by
  have p := m.hsplitY_pair M ha hb hab
  have q := m.hsplitY_pair M ha hc hac
  have r := m.hsplitY_pair M ha hd had
  have s := m.hsplitY_sum M ha hb hc hd hab hac had hbc hbd hcd
  unfold oddY at ho
  rw [ho,h1] at p
  rw [ho,h2] at q
  rw [ho,h3] at r
  cases ha' : m.sY M a <;> cases hb' : m.sY M b <;> cases hc' : m.sY M c <;> cases hd' : m.sY M d <;>
    simp [ha',hb',hc',hd'] at p q r s

end Sheehan.EightCutCensus
