import Mathproofs.Combinatorics.TernaryTokushigeJoint
import Mathproofs.Combinatorics.TernaryTokushigeBlocks

/-!
# Joint colour distributions of a product set

`count_inJoint` is the exact-coefficient counterpart of `BlockProduct.count_inProduct`: it
counts the words of a product set with a prescribed joint difference code. The proof splits off
one block at a time and uses the same regrouping argument with `distJ` in place of `distL`.
`count_total_bad_cols` identifies the number of words of the product set that fail the band of
one later centre, in any of the three colours, with `badL` of the joint distribution.
-/

namespace TokushigeJointBlocks

open TernaryCover TernaryContingency TernaryNumericRows PackedConv BlockDist BlockProduct
open PackedWindows PackedCoeff TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open TokushigeJoint
open ExactPairConvolution (weighted weighted_append weighted_map weighted_congr)
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add)

variable {κ : Type} [DecidableEq κ]

/-- Split a pair-mass sum at one label. -/
theorem pairMass_split (P : Digit → Digit → Nat) (K : κ) :
    ∀ (cols : List (κ × Digit)) (w : List Digit),
      pairMass P (cols.map Prod.snd) w = pairMass P (esub K cols) (selectT (kindMask K cols) w) +
        pairMass P ((others K cols).map Prod.snd) (selectF (kindMask K cols) w)
  | [], _ => by simp [esub, others, kindMask, pairMass, selectT, selectF]
  | (k, x) :: cs, [] => by
    simp only [selectT_nil, selectF_nil, pairMass, List.map_cons]
    cases esub K ((k, x) :: cs) <;> cases (others K ((k, x) :: cs)).map Prod.snd <;> rfl
  | (k, x) :: cs, d :: ds => by
    have ih := pairMass_split P K cs ds
    by_cases h : k = K
    · rw [esub_eq x cs h, others_eq x cs h, kindMask_eq x cs h]
      simp only [List.map_cons, selectT, selectF, pairMass] at ih ⊢
      omega
    · rw [esub_ne x cs h, others_ne x cs h, kindMask_ne x cs h]
      simp only [List.map_cons, selectT, selectF, pairMass] at ih ⊢
      omega

/-- The joint difference code is additive over the labels. -/
theorem diffCode_split (K : κ) (cols : List (κ × Digit)) (w : List Digit) :
    diffCode (cols.map Prod.snd) w = diffCode (esub K cols) (selectT (kindMask K cols) w) +
      diffCode ((others K cols).map Prod.snd) (selectF (kindMask K cols) w) := by
  unfold diffCode wordCounts
  simp only [difference_mass, pairMass_split _ K cols w]
  omega

/-- Words of a product set with a prescribed joint difference code. -/
def inJoint (ks : List κ) (m : κ → ColorCounts) (code : Nat)
    (cols : List (κ × Digit)) (w : List Digit) : Bool :=
  ks.all (fun K => decide (wordCounts (selectT (kindMask K cols) w) = m K)) &&
    decide (diffCode (cols.map Prod.snd) w = code)

/-- **Counting by joint difference code.** -/
theorem count_inJoint : ∀ (ks : List κ), ks.Nodup → ∀ (cols : List (κ × Digit)),
    (∀ c ∈ cols, c.1 ∈ ks) → ∀ (m : κ → ColorCounts) (code : Nat),
    count (inJoint ks m code cols) (words cols.length) =
      (convNest (ks.map fun K => distJ (m K) (wordCounts (esub K cols)))).getD code 0
  | [], _, [], _, m, code => by
    cases code <;> simp [inJoint, words, TernaryCover.count, diffCode, convNest, wordCounts, tally, bit,
      differenceWord]
  | [], _, c :: _, hcols, _, _ => absurd (hcols c List.mem_cons_self) (by simp)
  | K :: ks, hnd, cols, hcols, m, code => by
    have hK : K ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hne : ∀ K' ∈ ks, K' ≠ K := fun K' hK' e => hK (e ▸ hK')
    have hcols' : ∀ c ∈ others K cols, c.1 ∈ ks := by
      intro c hc
      obtain ⟨h1, h2⟩ := mem_others hc
      rcases List.mem_cons.mp (hcols c h1) with h | h
      · exact absurd h h2
      · exact h
    have hsplit : ∀ w ∈ words cols.length, inJoint (K :: ks) m code cols w =
        (decide (wordCounts (selectT (kindMask K cols) w) = m K) &&
          (decide (diffCode (esub K cols) (selectT (kindMask K cols) w) ≤ code) &&
          inJoint ks m (code - diffCode (esub K cols) (selectT (kindMask K cols) w))
            (others K cols) (selectF (kindMask K cols) w))) := by
      intro w _
      have hall : (ks.all fun K' => decide (wordCounts (selectT (kindMask K' (others K cols))
          (selectF (kindMask K cols) w)) = m K')) =
          ks.all fun K' => decide (wordCounts (selectT (kindMask K' cols) w) = m K') :=
        all_congr_mem fun K' hK' => by rw [select_others (hne K' hK') cols w]
      have hagree : decide (diffCode (cols.map Prod.snd) w = code) =
          decide (diffCode (esub K cols) (selectT (kindMask K cols) w) ≤ code ∧
            diffCode ((others K cols).map Prod.snd) (selectF (kindMask K cols) w) =
              code - diffCode (esub K cols) (selectT (kindMask K cols) w)) := by
        have he := diffCode_split K cols w
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          have hle : diffCode (esub K cols) (selectT (kindMask K cols) w) ≤ code := by omega
          exact ⟨hle, by omega⟩
        · intro h
          omega
      simp only [inJoint, List.all_cons, hall, hagree, Bool.and_assoc]
      by_cases h : diffCode (esub K cols) (selectT (kindMask K cols) w) ≤ code <;>
        simp_all [Bool.and_left_comm, decide_eq_false_iff_not]
    rw [count_congr_mem hsplit, ← kindMask_length K cols]
    rw [count_interleave (kindMask K cols) (fun u v => decide (wordCounts u = m K) &&
      (decide (diffCode (esub K cols) u ≤ code) &&
      inJoint ks m (code - diffCode (esub K cols) u) (others K cols) v)), nTrue_kindMask,
      nFalse_kindMask]
    simp only [count_and_const]
    have ih := fun t => count_inJoint ks hnd' (others K cols) hcols' m t
    simp only [ih]
    rw [map_congr_mem (fun K' hK' => by rw [esub_others (hne K' hK') cols])]
    have hreg := weighted_regroup (fun u => decide (wordCounts u = m K) &&
      decide (diffCode (esub K cols) u ≤ code)) (diffCode (esub K cols))
      (fun k => getDSub (convNest (ks.map fun K' => distJ (m K') (wordCounts (esub K' cols))))
        code k)
      (24 * (esub K cols).length + 1) (words (esub K cols).length) (fun u hu => by
        exact diffCode_lt _ _ ((mem_words_iff_length u _).mp hu).symm)
    have hfun : weighted (fun u => bit (decide (wordCounts u = m K)) *
        (bit (decide (diffCode (esub K cols) u ≤ code)) *
          (convNest (ks.map fun K' => distJ (m K') (wordCounts (esub K' cols)))).getD
            (code - diffCode (esub K cols) u) 0)) (words (esub K cols).length) =
        weighted (fun u => bit (decide (wordCounts u = m K) &&
          decide (diffCode (esub K cols) u ≤ code)) *
          getDSub (convNest (ks.map fun K' => distJ (m K') (wordCounts (esub K' cols)))) code
            (diffCode (esub K cols) u)) (words (esub K cols).length) := by
      apply weighted_congr
      intro u hu
      by_cases hg : diffCode (esub K cols) u ≤ code <;> simp [getDSub, hg, bit]
    rw [hfun, hreg]
    simp only [List.map_cons, convNest]
    rw [getD_conv, distJ_wordCounts, shiftCoeff_range]
    apply sumTo_congr
    intro k
    by_cases hk : k ≤ code
    · simp only [getDSub, hk, ite_true]
      intro hkN
      have hc : count (fun u => decide (wordCounts u = m K) &&
          decide (diffCode (esub K cols) u ≤ code) &&
          decide (diffCode (esub K cols) u = k)) (words (esub K cols).length) =
          count (fun u => decide (wordCounts u = m K) &&
            decide (diffCode (esub K cols) u = k)) (words (esub K cols).length) := by
        apply count_congr_mem
        intro u hu
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩
      exact congrArg (fun n => n * (convNest (ks.map fun K' =>
        distJ (m K') (wordCounts (esub K' cols)))).getD (code - k) 0) hc
    · intro hkN
      simp only [getDSub, hk, ite_false, Nat.mul_zero]

/-- The joint distribution over the nine labelled blocks. -/
def jointCols (m : Fin 9 → ColorCounts) (cs : List (Fin 9 × Digit)) : List Nat :=
  convNest ((List.finRange 9).map fun t => distJ (m t) (wordCounts (esub t cs)))

theorem sum9_esub_length (cs : List (Fin 9 × Digit)) :
    sum9 (fun t => (esub t cs).length) = cs.length := by
  simp only [esub_length_count]
  rw [← sum9_eq_map, ← total_eq_map, total_count]
  simp

theorem jointCols_length (cs : List (Fin 9 × Digit)) (hcs : cs.length = 22)
    (m : Fin 9 → ColorCounts) : (jointCols m cs).length = 529 := by
  have hnil : ∀ D ∈ (List.finRange 9).map
      (fun t => distJ (m t) (wordCounts (esub t cs))), D ≠ [] := by
    intro D hD
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hD
    simp [distJ]
  unfold jointCols
  rw [convNest_length _ hnil]
  simp only [List.map_map]
  rw [show (fun D : List Nat => D.length - 1) ∘
      (fun t : Fin 9 => distJ (m t) (wordCounts (esub t cs))) =
      (fun t => 24 * (esub t cs).length) by
    funext t
    simp [distJ_length, wordCounts_total]]
  rw [sum9_eq_map]
  have hsum := sum9_esub_length cs
  simp only [sum9] at hsum ⊢
  omega

theorem count_jointCols (cs : List (Fin 9 × Digit)) (m : Fin 9 → ColorCounts) (code : Nat) :
    count (fun w => inS (cs.map Prod.fst) m w &&
      decide (diffCode (cs.map Prod.snd) w = code)) (words cs.length) =
        (jointCols m cs).getD code 0 := by
  unfold jointCols
  rw [← count_inJoint (List.finRange 9) nodup_finRange9 cs
    (fun c _ => List.mem_finRange c.1) m code]
  congr 1
  funext w
  simp only [inS, inJoint, kindMask_map]

/-- Failing at least one colour band. -/
def badWord (k i : Nat) (e w : Word) : Bool :=
  !good k i (wordCounts (differenceWord e w))

theorem bad_bit_good (k i a b c : Nat) :
    TernaryBands.bad (k + 1 - i) (k + i) a b c =
      bit (!good k i (a, b, c)) := by
  by_cases ha : k + 1 ≤ a + i <;> by_cases ha' : a ≤ k + i <;>
    by_cases hb : k + 1 ≤ b + i <;> by_cases hb' : b ≤ k + i <;>
    by_cases hc : k + 1 ≤ c + i <;> by_cases hc' : c ≤ k + i <;>
    simp [TernaryBands.bad, TernaryBands.bit, good, goodColor, bit, ha, ha', hb, hb', hc, hc']
    <;> omega

theorem bad_diffCode (k i : Nat) (e w : Word) (hew : e.length = w.length)
    (he : e.length = 22) :
    TernaryBands.bad (k + 1 - i) (k + i) ((diffCode e w) / 23) ((diffCode e w) % 23)
      (22 - (diffCode e w) / 23 - (diffCode e w) % 23) = bit (badWord k i e w) := by
  have ht := wordCounts_total (differenceWord e w)
  rw [difference_length e w hew, he] at ht
  have hd : (diffCode e w) / 23 = (wordCounts (differenceWord e w)).1 ∧
      (diffCode e w) % 23 = (wordCounts (differenceWord e w)).2.1 := by
    unfold diffCode
    omega
  rw [hd.1, hd.2, show 22 - (wordCounts (differenceWord e w)).1 -
    (wordCounts (differenceWord e w)).2.1 = (wordCounts (differenceWord e w)).2.2 by omega]
  exact bad_bit_good k i _ _ _

set_option maxRecDepth 10000 in
/-- **Exact count of all three bad colour events**, using each joint coefficient once. -/
theorem count_total_bad_cols (k i : Nat) (cs : List (Fin 9 × Digit))
    (m : Fin 9 → ColorCounts) (hcs : cs.length = 22) :
    count (fun w => inS (cs.map Prod.fst) m w && badWord k i (cs.map Prod.snd) w)
      (words 22) = badL (k + 1 - i) (k + i) (jointCols m cs) := by
  have hlen : (cs.map Prod.snd).length = 22 := by simpa using hcs
  calc
    count (fun w => inS (cs.map Prod.fst) m w && badWord k i (cs.map Prod.snd) w) (words 22) =
        weighted (fun w => bit (inS (cs.map Prod.fst) m w) *
          TernaryBands.bad (k + 1 - i) (k + i)
            ((diffCode (cs.map Prod.snd) w) / 23) ((diffCode (cs.map Prod.snd) w) % 23)
            (22 - (diffCode (cs.map Prod.snd) w) / 23 - (diffCode (cs.map Prod.snd) w) % 23))
          (words 22) := by
      rw [count_eq_weighted]
      apply weighted_congr
      intro w hw
      have hwlen : w.length = 22 := (mem_words_iff_length w _).mp hw
      rw [bad_diffCode k i (cs.map Prod.snd) w (by rw [hlen, hwlen]) hlen]
      cases hs : inS (cs.map Prod.fst) m w <;> cases hb : badWord k i (cs.map Prod.snd) w <;>
        simp [bit]
    _ = sumTo (fun code => count (fun w =>
          inS (cs.map Prod.fst) m w && decide (diffCode (cs.map Prod.snd) w = code)) (words 22) *
          TernaryBands.bad (k + 1 - i) (k + i) (code / 23) (code % 23)
            (22 - code / 23 - code % 23)) 529 := by
      exact weighted_regroup
        (fun w => inS (cs.map Prod.fst) m w)
        (diffCode (cs.map Prod.snd))
        (fun code => TernaryBands.bad (k + 1 - i) (k + i) (code / 23) (code % 23)
          (22 - code / 23 - code % 23)) 529 (words 22) (by
          intro w hw
          have hwlen : w.length = 22 := (mem_words_iff_length w _).mp hw
          have hlt := diffCode_lt (cs.map Prod.snd) w (by rw [hlen, hwlen])
          omega)
    _ = sumTo (fun code => (jointCols m cs).getD code 0 *
          TernaryBands.bad (k + 1 - i) (k + i) (code / 23) (code % 23)
            (22 - code / 23 - code % 23)) 529 := by
      apply sumTo_congr
      intro code _
      have hc := count_jointCols cs m code
      rw [hcs] at hc
      rw [hc]
    _ = badL (k + 1 - i) (k + i) (jointCols m cs) := by
      rw [← jointCols_length cs hcs m, badL_eq_sumTo]

end TokushigeJointBlocks

#print axioms TokushigeJointBlocks.count_inJoint
#print axioms TokushigeJointBlocks.count_total_bad_cols
