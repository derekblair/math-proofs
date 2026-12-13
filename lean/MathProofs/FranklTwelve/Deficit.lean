import MathProofs.FranklTwelve.Triples

/-!
# A numerical restriction on the remaining configuration

Use the nested pair of Table I, row 30, with weights 2 on the support and 1 off
it. Add 11 to the share of each triple and 7 to that of each four-set. The
adjusted shares have a lower bound of 9 on the bottom slice and a further 42
on the large slices. The unadjusted share is nonpositive.
-/

namespace FranklHeightSix.VZ

open Finset Poonen

variable {F : Finset (Finset ℕ)} {h : ℕ}

private abbrev focus : Row := {row33 with inside := 2, outside := 1, gens := [15, 31]}

private theorem valid : focus.Valid := ⟨valid33.count, valid33.order, by decide⟩

private def charge (i : ℕ) := (if i = 3 then 11 else 0) + (if i = 4 then 7 else 0)

private def adjusted (k x : ℕ) := focus.value k x + charge (k + focus.size x)

private def price (k : ℕ) : ℕ :=
  if 7 ≤ k then 17 else if 6 ≤ k then 14 else if 5 ≤ k then 10 else if 4 ≤ k then 1 else 0

private def bottom (k : ℕ) := if k = 0 then 9 else 0

private def test (k : ℕ) :=
  focus.checkFor (adjusted k) k 3 (price k + bottom k) 0 [] (if k = 0 then [15] else [])

private theorem t3 : test 3 = true := rfl
private theorem t4 : test 4 = true := rfl

private theorem checked (k : ℕ) (hk : k ≤ 7) : test k = true := by
  interval_cases k
  · rfl
  · rfl
  · rfl
  · exact t3
  · exact t4
  all_goals rfl

private theorem estimate (hc : Counterexample h F) (h12 : (ground F).card = 12)
    {e : Fin 5 → ℕ} (he : Function.Injective e) (hm : univ.image e ∈ F)
    (hg : ∀ a ∈ focus.gens, ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a) :
    51 ≤ ∑ A ∈ F, (charge A.card : ℤ) := by
  let S := univ.image e
  let R := ground F \ S
  let bases := F.image (· \ S)
  let B := fun K => focus.codes e F K
  let gain := fun K : Finset ℕ => focus.share K.card (B K)
  let add := fun K : Finset ℕ => ∑ x ∈ B K, (charge (K.card + focus.size x) : ℤ)
  let paid := fun K : Finset ℕ => gain K + add K - (if K = ∅ then 9 else 0)
  have hr : R.card = 7 := by
    rw [show R = ground F \ S from rfl, card_sdiff, inter_eq_left.2 (subset_ground hm),
      h12, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have h0 : ∅ ∈ bases := mem_image.mpr ⟨S, hm, by simp⟩
  have low : ∀ K ∈ bases, ∀ i ≤ K.card, (price i : ℤ) ≤ paid K := by
    intro K hk i hi
    have hle : K.card ≤ 7 := by
      rw [← hr]
      obtain ⟨A, ha, rfl⟩ := mem_image.mp hk
      exact card_le_card (sdiff_subset_sdiff (subset_ground ha) subset_rfl)
    have c := Row.make_cube valid he hc.closed hm (by decide) hg hk
    have req : ∀ x ∈ (if K.card = 0 then [15] else []), x ∈ B K := by
      intro x hx
      split at hx
      next hz =>
        obtain rfl := card_eq_zero.mp hz
        obtain ⟨X, hX, hs, heq⟩ := hg 15 (by decide)
        refine mem_image.mpr ⟨X, (BM11.mem_slice_iff_union (disjoint_empty_left S)).mpr
          ⟨hs, by simpa⟩, heq.trans (List.mem_singleton.mp hx).symm⟩
      next => simp at hx
    have ht := c.lowerFor (wt := adjusted K.card) (tp := price K.card + bottom K.card)
      (tn := 0) valid (fun A ha => hc.three_le_card ha) (extra := []) (checked _ hle)
      (by simp) req
    have eq : ∑ x ∈ B K, ((adjusted K.card x : ℤ) - (focus.total : ℤ)) = gain K + add K := by
      unfold gain add Row.share
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [adjusted, Nat.cast_add]
      omega
    rw [eq, Nat.cast_add, Nat.cast_zero, sub_zero] at ht
    have hp : price i ≤ price K.card := by unfold price; split_ifs <;> omega
    unfold paid
    by_cases hem : K = ∅
    · have hb : bottom K.card = 9 := by simp [bottom, hem]
      simp only [hem, ite_true] at *
      omega
    · have hb : bottom K.card = 0 := by simp [bottom, hem]
      simp only [hem, ite_false]
      omega
  have lb := staircase hc h12 S paid (fun i => price i) low (by decide)
  change ∑ i ∈ range (R.card + 1), (price i : ℤ) ≤ ∑ K ∈ bases, paid K at lb
  rw [hr, show ∑ i ∈ range (7 + 1), (price i : ℤ) = 42 by decide] at lb
  simp only [paid, sum_sub_distrib, sum_add_distrib, sum_ite_eq', h0, ite_true] at lb
  have hu : ∑ K ∈ bases, gain K ≤ 0 := Row.sum_nonpos valid hc h12 he hm
  have heq : ∑ A ∈ F, (charge A.card : ℤ) = ∑ K ∈ bases, add K := by
    refine Eq.trans ?_ (Row.sum_codes valid he F (fun k i => (charge (k + i) : ℤ)))
    refine sum_congr rfl fun A _ => ?_
    have heq : (A \ S).card + (A ∩ S).card = A.card := by
      rw [card_sdiff, inter_comm S A, Nat.sub_add_cancel (card_le_card inter_subset_left)]
    exact congrArg (fun n => (charge n : ℤ)) heq.symm
  rw [heq]
  omega

/-- A counterexample has enough triples and four-sets to pay for the large slices. -/
theorem small_count (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    51 ≤ 11 * (F.filter (fun A => A.card = 3)).card +
      7 * (F.filter (fun A => A.card = 4)).card := by
  obtain ⟨A, ha, D, hd, hA, hD, hsub⟩ := nested hc h12
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (D \ A).card = 1 by
    rw [card_sdiff, inter_eq_left.mpr hsub, hA, hD])
  obtain ⟨p, -, hp⟩ := enumerate hA
  let e : Fin 5 → ℕ := ![p 0, p 1, p 2, p 3, b]
  let I : Finset (Fin 5) := {0, 1, 2, 3}
  have hI : I.image e = A := by
    rw [← hp, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp [I, e]
  have hs : univ.image e = D := by
    rw [show univ = insert 4 I by decide, image_insert, hI, show e 4 = b by rfl,
      ← singleton_union, ← hb, sdiff_union_of_subset hsub]
  have he : Function.Injective e := by
    have hin := (card_image_iff.mp (show (univ.image e).card = univ.card by
      rw [hs, hD, card_univ, Fintype.card_fin]))
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  have hm : univ.image e ∈ F := hs.symm ▸ hd
  have hg : ∀ a ∈ focus.gens, ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a := by
    intro x hx
    change x ∈ [15, 31] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact gen he I (hI.symm ▸ ha) (by decide)
    · exact gen he univ hm (by decide)
  have h := estimate hc h12 he hm hg
  simp only [charge, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, sum_add_distrib, ← sum_filter,
    sum_const, nsmul_eq_mul, Nat.cast_ofNat] at h
  omega

end FranklHeightSix.VZ
