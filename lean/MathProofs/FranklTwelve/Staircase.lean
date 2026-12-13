import MathProofs.FranklHeightSix.Published.FranklElevenB
import MathProofs.FranklHeightSix.Minimality

/-!
# Accounting for positive large slices

On a twelve-point ground, the eleven-element theorem forces separation. Restrict
the usual staircase argument to the coordinates outside a support. This supplies
distinct large bases even if the family is not a global minimum.
-/

namespace FranklHeightSix.VZ

open Finset

variable {F : Finset (Finset ℕ)} {h : ℕ}

/-- Deleting a point must identify two members, or we would have a smaller ground. -/
theorem collision (hc : Counterexample h F) (hn : (ground F).card = 12)
    (x : ℕ) (hx : x ∈ ground F) : ¬ Set.InjOn (·.erase x) (F : Set (Finset ℕ)) := by
  intro hinj
  have hs : ({x} : Finset ℕ) ∉ F := fun hm => by
    have := hc.three_le_card hm
    simp at this
  have ht := (hc.image_erase hinj hs).twelve_le_ground
  rw [ground_image_erase, card_erase_of_mem hx, hn] at ht
  omega

theorem separating (hc : Counterexample h F) (hn : (ground F).card = 12) : Separating F := by
  intro x _ y hy hxy
  by_contra hno
  push Not at hno
  apply collision hc hn y hy
  intro A hA B hB hAB
  change A.erase y = B.erase y at hAB
  ext z
  by_cases hz : z = y
  · subst z
    rw [← hno A hA, ← hno B hB]
    simpa [mem_erase, hxy] using congrArg (x ∈ ·) hAB
  · simpa [mem_erase, hz] using congrArg (z ∈ ·) hAB

/-- Restrict to bases that miss some element of D. Removing its least frequent
point produces an additional base containing the rest of D. -/
private theorem lower_missing (hc : Counterexample h F) (hn : (ground F).card = 12)
    (S : Finset ℕ) (gain : Finset ℕ → ℤ) (price : ℕ → ℤ)
    (pos : ∀ K ∈ F.image (· \ S), 0 ≤ gain K)
    (lb : ∀ K ∈ F.image (· \ S), ∀ i ≤ K.card, price i ≤ gain K)
    (D : Finset ℕ) (hd : D ⊆ ground F \ S) :
    ∑ i ∈ range D.card, price i ≤
      ∑ K ∈ (F.image (· \ S)).filter (fun K => ¬ D ⊆ K), gain K := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmin⟩ := exists_min_image D (freq F) hne
    have hg : D ⊆ ground F := hd.trans sdiff_subset
    have hav : avoidTop F x ∈ F := by
      apply avoidTop_mem hc.closed
      by_contra h
      push Not at h
      have eq : freq F x = F.card := by unfold freq; rw [filter_true_of_mem h]
      have := hc.noMajority x
      have := card_pos.mpr hc.nonempty
      omega
    let K := avoidTop F x \ S
    have hk : K ∈ F.image (· \ S) := mem_image_of_mem _ hav
    have sub : D.erase x ⊆ K := by
      intro y hy
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp (hd hy)).2⟩
      by_contra hn'
      exact (not_lt.mpr (hmin _ hy)) (freq_lt_of_dom (not_mem_avoidTop_iff.mp hn')
        (separating hc hn y (hg hy) x (hg hx) hne))
    let missing := fun E : Finset ℕ => (F.image (· \ S)).filter (fun T => ¬ E ⊆ T)
    have incl : insert K (missing (D.erase x)) ⊆ missing D := by
      intro T ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨hk, fun he => not_mem_avoidTop x (mem_sdiff.mp (he hx)).1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp ht).1, fun he =>
          (mem_filter.mp ht).2 ((erase_subset x D).trans he)⟩
    have hnot : K ∉ missing (D.erase x) := fun hm => (mem_filter.mp hm).2 sub
    have step := ih (D.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hd)
    have ce : D.card = (D.erase x).card + 1 := (card_erase_add_one hx).symm
    rw [ce, sum_range_succ, add_comm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (f := gain)
      (fun T ht _ => pos _ (mem_filter.mp ht).1))
    rw [sum_insert hnot]
    exact add_le_add (lb K hk _ (card_le_card sub)) step

/-- The union of the family gives one final base containing every outside point. -/
theorem staircase (hc : Counterexample h F) (hn : (ground F).card = 12)
    (S : Finset ℕ) (paid : Finset ℕ → ℤ) (price : ℕ → ℤ)
    (lb : ∀ K ∈ F.image (· \ S), ∀ i ≤ K.card, price i ≤ paid K) (h0 : 0 ≤ price 0) :
    ∑ i ∈ range ((ground F \ S).card + 1), price i ≤ ∑ K ∈ F.image (· \ S), paid K := by
  let R := ground F \ S
  let bases := F.image (· \ S)
  have ht : R ∈ bases := mem_image.mpr ⟨_, hc.closed.ground_mem hc.nonempty, rfl⟩
  have pos : ∀ K ∈ bases, 0 ≤ paid K := fun K hk => h0.trans (lb K hk 0 (Nat.zero_le _))
  have sub : bases.filter (fun K => ¬ R ⊆ K) ⊆ bases.erase R := by
    intro K hk
    exact mem_erase.mpr ⟨fun he => (mem_filter.mp hk).2 (he ▸ subset_rfl), (mem_filter.mp hk).1⟩
  have hl := lower_missing hc hn S paid price pos lb R subset_rfl
  rw [sum_range_succ, add_comm]
  rw [← add_sum_erase bases paid ht]
  exact add_le_add (lb R ht _ le_rfl) (hl.trans (sum_le_sum_of_subset_of_nonneg sub
    fun K hk _ => pos K (mem_of_mem_erase hk)))

/-- Compare the staircase credit with the maximum loss from exceptional bases. -/
theorem budget (hc : Counterexample h F) (hn : (ground F).card = 12)
    (S : Finset ℕ) (gain : Finset ℕ → ℤ) (price : ℕ → ℤ)
    (bad : Finset ℕ → Prop) [DecidablePred bad] (cost : ℤ)
    (lb : ∀ K ∈ F.image (· \ S), ∀ i ≤ K.card,
      price i ≤ gain K + (if bad K then cost else 0))
    (h0 : 0 ≤ price 0) (hu : ∑ K ∈ F.image (· \ S), gain K ≤ 0) :
    ∑ i ∈ range ((ground F \ S).card + 1), price i ≤
      ((F.image (· \ S)).filter bad).card * cost := by
  let paid := fun K => gain K + (if bad K then cost else 0)
  refine (staircase hc hn S paid price lb h0).trans ?_
  simp only [paid, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_of_nonpos_left hu

end FranklHeightSix.VZ
