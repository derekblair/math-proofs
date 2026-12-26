import MathProofs.ATSPCore.Optimum
import MathProofs.ATSPCore.Magnitude
import MathProofs.ATSPCore.Rates

/-! Counts for the concrete generators and the packed-word recursion.
These count candidates and calls, independent of bit operation costs. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I]

def candidates (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :=
  ∑ A ∈ (univ : Finset I).powerset,
    ∑ W ∈ smallSets (I × I) (A.card-1),
      ∑ _B ∈ smallSets (V × V) W.card, (settings V I (fixBudget A W L)).card

def extras (n a L : ℕ) :=
  2^a * ((a*a+1)^a * ((n*n+1)^a * (n*((a+1)*n)+1)^(a+a*(L+3))))

omit [Fintype V] [Fintype I] in
lemma sum_ceiling {α : Type} {F : Finset α} {f : α → ℕ} {n b : ℕ}
    (size : F.card ≤ n) (h : ∀ x ∈ F, f x ≤ b) : (∑ x ∈ F, f x) ≤ n*b := by
  calc
    _ ≤ ∑ _x ∈ F, b := sum_le_sum h
    _ = F.card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

lemma small_size {α : Type} [Fintype α] {k : ℕ} {F : Finset α}
    (h : F ∈ smallSets α k) : F.card ≤ k := by
  induction k generalizing F with
  | zero =>
    simp [smallSets,sequenceSet] at h
    simp [h]
  | succ k ih =>
    rw [smallSets,sequenceSet] at h
    rcases mem_union.mp h with a|b
    · exact Nat.le_succ_of_le (ih a)
    obtain ⟨⟨x,T⟩,hm,rfl⟩ := mem_image.mp b
    exact (card_insert_le x T).trans (Nat.succ_le_succ (ih (mem_product.mp hm).2))

lemma small_count {α : Type} [Fintype α] (k : ℕ) :
    (smallSets α k).card ≤ (Fintype.card α + 1)^k := by
  unfold smallSets
  exact (sequence_count ..).trans (by rw [card_univ])

theorem candidate_bound (V I : Type) [Fintype V] [Fintype I] (L : ℕ) :
    candidates V I L ≤ extras (Fintype.card V) (Fintype.card I) L := by
  unfold candidates extras
  apply sum_ceiling (by simp)
  intro A _
  have ha := card_le_univ A
  apply sum_ceiling
  · apply (small_count _).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  intro W hw
  have hW := small_size hw
  apply sum_ceiling
  · apply (small_count _).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  intro B _
  apply (sequence_count ..).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_option]
  exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add ha (Nat.mul_le_mul_right _ (by omega)))

variable {P : Parts V} {S : Finset V} {d s L : ℕ}

theorem cut_sizes (h : P ∈ cutsOf S d s) :
    (P.suffix S).card = s ∧ P.exits.card ≤ d := by
  obtain ⟨X,hx,h⟩ := mem_biUnion.mp h
  obtain ⟨E,he,h⟩ := mem_biUnion.mp h
  obtain ⟨T,_,rfl⟩ := mem_image.mp h
  obtain ⟨xs,xc⟩ := mem_powersetCard.mp hx
  obtain ⟨ex,ec⟩ := mem_powersetCard.mp he
  constructor
  · have eq : S \ ((S \ X) ∪ E) = X \ E := by
      ext x
      have h : x ∈ X → x ∈ S := fun a => xs a
      simp only [mem_sdiff,mem_union]
      tauto
    change (S \ ((S \ X) ∪ E)).card = s
    rw [eq,card_sdiff_of_subset ex,xc,ec,Nat.add_sub_cancel_left]
  apply le_trans _ ec.le
  apply card_le_card
  intro x h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact (mem_union.mp a).resolve_left fun z => b (mem_union_left _ z)

def visits (P : Parts V) (k : ℕ) :=
  Word.calls (Fintype.card (Packing.State P.exits.toList P.letters)) k P.letters.card

theorem visits_bound (h : P ∈ cutsOf S d s) (sh : P.Shape S L)
    (k : ℕ) : visits P k ≤
      4^((univ \ S).card+s) * (1+4*(((univ \ S).card+1)*((univ \ S).card+s+1)))^k := by
  have q := (P.alphabet_size sh).trans (congrArg ((univ \ S).card + ·) (cut_sizes h).1)
  apply (Word.calls_bound ..).trans
  rw [q]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply (Packing.state_bound ..).trans
  rw [q,length_toList]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ sh.paths)

def visitFactor (m s k : ℕ) := (1+4*((m+1)*(m+s+1)))^k

theorem layer_bound (S : Finset V) (d s L k : ℕ) :
    ((∑ P ∈ (cutsOf S d s).filter (fun P => P.Shape S L), visits P k : ℕ) : ℚ) ≤
      branch S.card (univ \ S).card d s * visitFactor (univ \ S).card s k := by
  have h := sum_ceiling (f := fun P => visits P k)
    ((card_filter_le (cutsOf S d s) (fun P => P.Shape S L)).trans (cuts_count S d s))
    (fun P hp => visits_bound (mem_filter.mp hp).1 (mem_filter.mp hp).2 k)
  apply (Nat.cast_le.mpr h).trans_eq
  unfold branch visitFactor
  push_cast
  ring

end ATSPCore
