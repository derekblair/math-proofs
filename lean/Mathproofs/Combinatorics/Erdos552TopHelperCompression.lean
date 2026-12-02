import Mathproofs.Combinatorics.Erdos552TightPartnerDeletion

/-! Signed-weight helper compression and an exact arbitrary-subset survivor inequality. -/
namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Select exactly k largest weights by successively taking a maximum.
This does not assume nonnegative individual weights. -/
theorem exists_dominating_weight_subset (H : Finset V) (b : V → ℤ) (k : ℕ)
    (hk : k ≤ H.card) :
    ∃ S ⊆ H, S.card = k ∧
      ∀ u ∈ S, ∀ v ∈ H \ S, b v ≤ b u := by
  classical
  induction k generalizing H with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  | succ k ih =>
    have hpos : 0 < H.card := by omega
    obtain ⟨u,hu,hm⟩ := Finset.exists_max_image H b (Finset.card_pos.mp hpos)
    have er := Finset.card_erase_add_one hu
    have room : k ≤ (H.erase u).card := by omega
    obtain ⟨S,hS,nS,dom⟩ := ih (H.erase u) room
    have notIn : u ∉ S := fun h => Finset.notMem_erase u H (hS h)
    refine ⟨insert u S,?_,?_,?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with e | h
      · exact e.symm ▸ hu
      · exact Finset.mem_of_mem_erase (hS h)
    · rw [Finset.card_insert_of_notMem notIn,nS]
    · intro a ha c hc
      have hcH := (Finset.mem_sdiff.mp hc).1
      have hcS := (Finset.mem_sdiff.mp hc).2
      rcases Finset.mem_insert.mp ha with e | ha
      · exact e.symm ▸ hm c hcH
      · apply dom a ha c
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_erase.mpr ⟨?_,hcH⟩,?_⟩
        · intro he
          exact hcS (Finset.mem_insert.mpr (Or.inl he))
        · intro he
          exact hcS (Finset.mem_insert_of_mem he)

/-- Exact averaging inequality for a top-k subset, valid for all
integer weights, including negative weights and ties. -/
theorem exists_top_weight_subset (H : Finset V) (b : V → ℤ) (k : ℕ)
    (hk : k ≤ H.card) :
    ∃ S ⊆ H, S.card = k ∧
      (k : ℤ)*(∑ u ∈ H, b u) ≤ (H.card : ℤ)*(∑ u ∈ S, b u) := by
  classical
  obtain ⟨S,hS,nS,dom⟩ := exists_dominating_weight_subset H b k hk
  let B := H \ S
  have pairBound (v : V) (hv : v ∈ B) :
      (S.card : ℤ)*b v ≤ ∑ u ∈ S, b u := by
    calc
      _ = ∑ _u ∈ S, b v := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun u hu => dom u hu v hv)
  have cross : (S.card : ℤ)*(∑ v ∈ B, b v) ≤
      (B.card : ℤ)*(∑ u ∈ S, b u) := by
    calc
      _ = ∑ v ∈ B, (S.card : ℤ)*b v := by rw [Finset.mul_sum]
      _ ≤ ∑ _v ∈ B, (∑ u ∈ S, b u) := Finset.sum_le_sum pairBound
      _ = _ := by simp [nsmul_eq_mul]
  have sumAll : (∑ v ∈ B, b v)+(∑ u ∈ S, b u) = ∑ u ∈ H, b u :=
    Finset.sum_sdiff hS
  have cardAll : (B.card : ℤ)+(S.card : ℤ) = (H.card : ℤ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hS)
  refine ⟨S,hS,nS,?_⟩
  calc
    (k : ℤ)*(∑ u ∈ H, b u) =
        (S.card : ℤ)*(∑ v ∈ B, b v)+(S.card : ℤ)*(∑ u ∈ S, b u) := by
      rw [← nS,← sumAll,mul_add]
    _ ≤ (B.card : ℤ)*(∑ u ∈ S, b u)+(S.card : ℤ)*(∑ u ∈ S, b u) :=
      add_le_add_left cross _
    _ = (H.card : ℤ)*(∑ u ∈ S, b u) := by rw [← add_mul,cardAll]

/-- In the small-T regime, the full signed total q/2 and the helper
count bound e*T≤C*q suffice to keep at most k helpers of score at least T. -/
theorem compress_small_helpers (H : Finset V) (b : V → ℤ)
    (q T C k : ℕ) (hT : 0 < T) (small : 2*T ≤ q) (cap : 2*C ≤ k)
    (size : H.card*T ≤ C*q) (mass : (q : ℤ) ≤ 2*(∑ u ∈ H, b u)) :
    ∃ S ⊆ H, S.card ≤ k ∧ (T : ℤ) ≤ ∑ u ∈ S, b u := by
  classical
  by_cases h : H.card ≤ k
  · have hs : 2*(T : ℤ) ≤ q := by exact_mod_cast small
    exact ⟨H,(fun _ h => h),h,by omega⟩
  have hk : k ≤ H.card := by omega
  obtain ⟨S,hS,nS,score⟩ := exists_top_weight_subset H b k hk
  have k0 : (0 : ℤ) ≤ k := by positivity
  have q0 : (0 : ℤ) ≤ q := by positivity
  have size' : (H.card : ℤ)*T ≤ (C : ℤ)*q := by exact_mod_cast size
  have cap' : 2*(C : ℤ) ≤ k := by exact_mod_cast cap
  have a := mul_le_mul_of_nonneg_left mass k0
  have d := mul_le_mul_of_nonneg_right cap' q0
  have pos : (0 : ℤ) < 2*(H.card : ℤ) := by
    have epos : 0 < H.card := by omega
    exact mul_pos (by norm_num) (by exact_mod_cast epos)
  refine ⟨S,hS,nS.le,?_⟩
  by_contra hn
  have bad : (∑ u ∈ S, b u) < (T : ℤ) := lt_of_not_ge hn
  have gap := mul_pos pos (sub_pos.mpr bad)
  nlinarith only [a,d,score,size',gap]

/-- If T is larger than q/2, every helper fits the same fixed k bound.
An additive signed error in the full score remains an additive error. -/
theorem compress_large_helpers (H : Finset V) (b : V → ℤ)
    (q T C k : ℕ) (E : ℤ) (hT : 0 < T) (large : q < 2*T)
    (T_le_q : T ≤ q) (cap : 2*C ≤ k)
    (size : H.card*T ≤ C*q) (mass : (q : ℤ)-E ≤ ∑ u ∈ H, b u) :
    ∃ S ⊆ H, S.card ≤ k ∧ (T : ℤ)-E ≤ ∑ u ∈ S, b u := by
  have bounded : H.card ≤ k := by
    by_contra h
    have hC : 2*C < H.card := by omega
    have lo := Nat.mul_lt_mul_of_pos_right hC hT
    have hi := Nat.mul_le_mul_left C (Nat.le_of_lt large)
    have he : C*(2*T) = (2*C)*T := by ring
    rw [he] at hi
    exact (not_lt_of_ge (size.trans hi)) lo
  have tq : (T : ℤ) ≤ q := by exact_mod_cast T_le_q
  exact ⟨H,(fun _ h => h),bounded,by omega⟩

namespace Neighborhoods

/-- Exact per-helper score from the local loss identity. The subtraction
is integer subtraction, so negative weights are retained. -/
def deletionWeight (G : Neighborhoods V) (W : Finset V) (z : V → ℕ) (v : V) : ℤ :=
  ((G.N v \ W).card : ℤ)-1+z v-(if v ∈ W then 1 else 0)

private theorem cardinal_biUnion_upper_int (S : Finset V) (P : V → Finset V) :
    ((S.biUnion P).card : ℤ) ≤ ∑ v ∈ S, ((P v).card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hn ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hn]
    have h : ((P v ∪ S.biUnion P).card : ℤ) ≤ (P v).card+(S.biUnion P).card := by
      exact_mod_cast (Finset.card_union_le (P v) (S.biUnion P))
    exact h.trans (add_le_add_right ih _)

/-- Any set of deleted vertices costs at most its size times q, less
its signed total weight. Thus the assertion applies to an actual
selected subset of the helpers, not only to the full helper set. -/
theorem arbitrary_subset_survivor_bound (G : Neighborhoods V) (W S : Finset V)
    (z : V → ℕ) (q : ℕ) (degs : ∀ v, (G.N v).card+z v=q+1) :
    (W.card : ℤ)+(∑ v ∈ S, G.deletionWeight W z v) ≤
      ((G.survivors W S).card : ℤ)+(S.card : ℤ)*q := by
  classical
  let Lost := S.biUnion (G.lostAt W)
  have lostSub : Lost ⊆ W := by
    intro u hu
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hv with h | h
    · exact (Finset.mem_inter.mp h).2
    · by_cases hw : v ∈ W
      · have e : u=v := by simpa [hw] using h
        exact e.symm ▸ hw
      · simp [hw] at h
  have cardSurv : ((G.survivors W S).card : ℤ)+(Lost.card : ℤ)=(W.card : ℤ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card lostSub)
  have lostMass : (Lost.card : ℤ) ≤ ∑ v ∈ S, ((G.lostAt W v).card : ℤ) :=
    cardinal_biUnion_upper_int S (G.lostAt W)
  have total : (∑ v ∈ S, ((G.lostAt W v).card : ℤ))+
      (∑ v ∈ S, G.deletionWeight W z v)=(S.card : ℤ)*q := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (q : ℤ) :=
        Finset.sum_congr rfl (fun v _ => G.lostAt_weight W z q degs v)
      _ = _ := by simp [nsmul_eq_mul]
  omega

/-- Plugging in the top-helper selection gives the actual surviving
full vertices at the small-T score target. -/
theorem compress_small_then_preserve_full (G : Neighborhoods V) (W H : Finset V)
    (z : V → ℕ) (q T C k : ℕ) (degs : ∀ v, (G.N v).card+z v=q+1)
    (hT : 0 < T) (small : 2*T ≤ q) (cap : 2*C ≤ k)
    (size : H.card*T ≤ C*q)
    (mass : (q : ℤ) ≤ 2*(∑ u ∈ H, G.deletionWeight W z u)) :
    ∃ S ⊆ H, S.card ≤ k ∧
      (W.card : ℤ)+(T : ℤ) ≤ ((G.survivors W S).card : ℤ)+(S.card : ℤ)*q := by
  obtain ⟨S,hS,nS,score⟩ :=
    compress_small_helpers H (G.deletionWeight W z) q T C k hT small cap size mass
  have exactBound := G.arbitrary_subset_survivor_bound W S z q degs
  exact ⟨S,hS,nS,(add_le_add_right score _).trans exactBound⟩

end Neighborhoods

/-- Both cutoff regimes give one bounded real deletion set with
the same common additive slack in the full-survivor budget. -/
theorem compress_then_preserve_full (G : Neighborhoods V) (W H : Finset V)
    (z : V → ℕ) (q T C k : ℕ) (E : ℤ) (degs : ∀ v, (G.N v).card+z v=q+1)
    (hT : 0 < T) (tq : T ≤ q) (cap : 2*C ≤ k) (size : H.card*T ≤ C*q)
    (err : 0 ≤ E)
    (smallMass : 2*T ≤ q → (q : ℤ) ≤ 2*(∑ u ∈ H, G.deletionWeight W z u))
    (largeMass : q < 2*T → (q : ℤ)-E ≤ ∑ u ∈ H, G.deletionWeight W z u) :
    ∃ S ⊆ H, S.card ≤ k ∧
      (W.card : ℤ)+(T : ℤ)-E ≤ ((G.survivors W S).card : ℤ)+(S.card : ℤ)*q := by
  by_cases small : 2*T ≤ q
  · obtain ⟨S,hS,nS,score⟩ :=
      G.compress_small_then_preserve_full W H z q T C k degs hT small cap size
        (smallMass small)
    exact ⟨S,hS,nS,by omega⟩
  · have large : q < 2*T := by omega
    obtain ⟨S,hS,nS,score⟩ :=
      compress_large_helpers H (G.deletionWeight W z) q T C k E hT large tq cap size
        (largeMass large)
    have bound := G.arbitrary_subset_survivor_bound W S z q degs
    exact ⟨S,hS,nS,by omega⟩

#print axioms Mathproofs.Erdos552TightPartnerDeletion.exists_dominating_weight_subset
#print axioms Mathproofs.Erdos552TightPartnerDeletion.exists_top_weight_subset
#print axioms Mathproofs.Erdos552TightPartnerDeletion.compress_small_helpers
#print axioms Mathproofs.Erdos552TightPartnerDeletion.compress_large_helpers
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.arbitrary_subset_survivor_bound
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.compress_small_then_preserve_full

#print axioms Mathproofs.Erdos552TightPartnerDeletion.compress_then_preserve_full

end Mathproofs.Erdos552TightPartnerDeletion
