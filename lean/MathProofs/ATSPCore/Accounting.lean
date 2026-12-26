import MathProofs.ATSPCore.Evaluation
import MathProofs.ATSPCore.Work

/-! Count matching attempts and recursive word calls. A repeated
specification of the same set of pins is charged on every visit. -/
noncomputable section
namespace ATSPCore.Stream
open Finset
open scoped Classical
variable {α β V I : Type}

/-- The skip alternative and all put alternatives of the generator
are charged separately. This fold has no deduplication. -/
def tally (S : Finset α) (z : β) (put : α → β → β) : ℕ → (β → ℕ) → ℕ
  | 0, f => f z
  | k+1, f => tally S z put k f +
      ∑ a ∈ S, tally S z put k (fun b => f (put a b))

lemma tally_bound [DecidableEq β] {S : Finset α} {z : β} {put : α → β → β}
    {k cap : ℕ} {f : β → ℕ} (h : ∀ b ∈ sequenceSet S z put k, f b ≤ cap) :
    tally S z put k f ≤ (S.card+1)^k * cap := by
  induction k generalizing f with
  | zero => simpa [tally] using h z (by simp [sequenceSet])
  | succ k ih =>
    rw [tally,pow_succ',mul_assoc,add_mul,one_mul,add_comm (S.card * _)]
    rw [sequenceSet] at h
    apply Nat.add_le_add (ih fun b hb => h b (mem_union_left _ hb))
    apply sum_ceiling (le_refl _)
    intro a ha
    apply ih
    intro b hb
    exact h _ (mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩))

def repeatSmall (α : Type) [Fintype α] (k : ℕ) (f : Finset α → ℕ) :=
  tally univ (∅ : Finset α) insert k f

lemma repeat_bound [Fintype α] {k cap : ℕ} {f : Finset α → ℕ}
    (h : ∀ b ∈ smallSets α k, f b ≤ cap) :
    repeatSmall α k f ≤ (Fintype.card α+1)^k * cap := by
  simpa only [repeatSmall,card_univ] using tally_bound h

variable [Fintype V] [Fintype I]

def attempts (P : Parts V) (A : Finset I) (W : Finset (I × I)) (B : Finset (V × V))
    (L : ℕ) :=
  tally univ (⟨∅,fun _ => none,id⟩ : Fixed V I) putRow (fixBudget A W L)
    fun a => if linkTest P A W B L a then 1 else 0

def batch (I : Type) [Fintype I] (P : Parts V) (S : Finset V) (L k : ℕ) :=
  if P.Shape S L then
    ∑ A ∈ (univ : Finset I).powerset,
      repeatSmall (I × I) (A.card-1) fun W =>
        repeatSmall (V × V) W.card fun B =>
          if treeTest P A W B then attempts P A W B L + visits P k else 0
  else 0

/-- For a given physical branch, bound the total number of matching
attempts and calls of the word procedure, counting the root itself. -/
theorem batch_bound (I : Type) [Fintype I] (P : Parts V) (S : Finset V) (L k : ℕ) :
    batch I P S L k ≤ extras (Fintype.card V) (Fintype.card I) L * (1 + visits P k) := by
  let a := Fintype.card I
  let n := Fintype.card V
  let b := n*((a+1)*n)+1
  let r := b^(a+a*(L+3))
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by unfold b; omega)
  rw [batch]
  split
  · unfold extras
    rw [mul_assoc,mul_assoc,mul_assoc]
    apply sum_ceiling (by simp)
    intro A _
    have ha : A.card ≤ a := card_le_univ _
    refine le_trans (repeat_bound (cap := (n*n+1)^a * (r * (1+visits P k))) ?_) ?_
    · intro W hw
      have hW : W.card ≤ a := (small_size hw).trans (by omega)
      refine le_trans (repeat_bound (cap := r * (1+visits P k)) ?_) ?_
      · intro B _
        split
        · have h : attempts P A W B L ≤ r := by
            unfold attempts
            refine le_trans (tally_bound (cap := 1) (fun _ _ => by split <;> omega)) ?_
            rw [mul_one,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_option]
            exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add ha (Nat.mul_le_mul_right _ hW))
          rw [mul_add,mul_one]
          exact Nat.add_le_add h (le_mul_of_one_le_left (Nat.zero_le _) hr)
        exact Nat.zero_le _
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hW)
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.zero_le _

def layer (I : Type) [Fintype I] (S : Finset V) (d s L k : ℕ) :=
  ∑ X ∈ S.powersetCard (d+s), ∑ E ∈ X.powersetCard d,
    ∑ T ∈ (univ \ S).powersetCard d,
      batch I ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩ S L k

theorem layer_limit (I : Type) [Fintype I] (S : Finset V) (d s L k : ℕ) :
    let m := (univ \ S).card
    (layer I S d s L k : ℚ) ≤ branch S.card m d s *
      (2 * extras (Fintype.card V) (Fintype.card I) L * visitFactor m s k : ℕ) := by
  let m := (univ \ S).card
  let a := extras (Fintype.card V) (Fintype.card I) L
  let g := 4^(m+s)*visitFactor m s k
  have pos : 1 ≤ g := Nat.succ_le_of_lt (by unfold g visitFactor; positivity)
  have lim : layer I S d s L k ≤ S.card.choose (d+s) *
      ((d+s).choose d * (m.choose d * (a * (2*g)))) := by
    apply sum_ceiling (card_powersetCard ..).le
    intro X hx
    apply sum_ceiling
    · rw [card_powersetCard,(mem_powersetCard.mp hx).2]
    intro E he
    apply sum_ceiling (card_powersetCard ..).le
    intro T ht
    let P : Parts V := ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩
    have mem : P ∈ cutsOf S d s := mem_biUnion.mpr ⟨X,hx,mem_biUnion.mpr
      ⟨E,he,mem_image.mpr ⟨T,ht,rfl⟩⟩⟩
    by_cases sh : P.Shape S L
    · have bound : visits P k ≤ g := visits_bound mem sh k
      exact (batch_bound I P S L k).trans (Nat.mul_le_mul_left _ (by omega))
    change batch I P S L k ≤ _
    rw [batch,ite_eq_right sh]
    exact Nat.zero_le _
  apply (Nat.cast_le.mpr lim).trans_eq
  change _ = branch S.card m d s * ((2 * a * visitFactor m s k : ℕ) : ℚ)
  unfold branch g
  push_cast
  ring

end ATSPCore.Stream
