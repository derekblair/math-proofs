import Mathproofs.Combinatorics.TournamentDiameterFourOneSided

/-! Actual aligned-leaf completion after choosing a ranked radius-two core. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.SignedWing (WingVertex WingArc AttachmentWitness)

variable {K V : Type*} [DecidableEq V]

/-- Place all rank-deficit crossing jobs, then place the uniform jobs
    in the actual remaining seats. A buffer of aligned demand may
    pay for a one-seat stricter crossing deadline. -/
theorem allocate_crossings_then_aligned (n m : ℕ) (d : Fin n → ℕ) (e : Fin m → ℕ)
    (PC : Fin n → Finset V) (PA : Fin m → Finset V) (buffer : ℕ)
    (pay : buffer ≤ ∑ j : Fin m, e j) (positive : ∀ i, 0 < d i)
    (crossRoom : ∀ i, (∑ j : Fin n, d j)+(∑ j : Fin m, e j) ≤
      (PC i).card+i.val+buffer)
    (alignRoom : ∀ i, (∑ j : Fin n, d j)+(∑ j : Fin m, e j) ≤ (PA i).card) :
    ∃ C : Fin n → Finset V, ∃ U : Fin m → Finset V,
      (∀ i, C i ⊆ PC i ∧ (C i).card = d i) ∧
      (∀ i, U i ⊆ PA i ∧ (U i).card = e i) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i j, Disjoint (C i) (U j)) := by
  classical
  have rooms (i : Fin n) : (∑ j : Fin n, d j) ≤ (PC i).card+i.val := by
    have h := crossRoom i
    omega
  obtain ⟨C,hC,dC⟩ := allocate_rank_deficit n d PC positive rooms
  let used := (Finset.univ : Finset (Fin n)).biUnion C
  have pd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint C :=
    fun _ _ _ _ hn => dC hn
  have cUsed : used.card = ∑ j : Fin n, d j := by
    change ((Finset.univ : Finset (Fin n)).biUnion C).card = _
    rw [Finset.card_biUnion pd]
    exact Finset.sum_congr rfl (fun j _ => (hC j).2)
  have aRoom : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < e i →
      (∑ j : Fin m, e j) ≤ (PA i \ used).card := by
    intro i _ _
    have loss : (PA i).card ≤ (PA i \ used).card+used.card :=
      Finset.card_le_card_sdiff_add_card
    have h := alignRoom i
    omega
  obtain ⟨U,hU,dU⟩ :=
    allocate_uniform_pools Finset.univ e (fun i => PA i \ used) aRoom
  refine ⟨C,U,hC,?_,dC,?_,?_⟩
  · intro i
    have h := hU i (Finset.mem_univ _)
    exact ⟨(fun _ hz => (Finset.mem_sdiff.mp (h.1 hz)).1),h.2⟩
  · intro i j hn
    exact dU i (Finset.mem_univ _) j (Finset.mem_univ _) hn
  · intro i j
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact (Finset.mem_sdiff.mp ((hU j (Finset.mem_univ _)).1 hw)).2
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩)

/-- An exact partition of the positive-demand labels of one signed wing
    into rank-ordered crossings and aligned jobs. The extra offset of
    the incoming crossings in the aligned proof is carried by buffer. -/
structure PriorityWing (n m : ℕ) (d : K → ℕ) (pool : K → Finset V) where
  label : Fin n ⊕ Fin m ↪ K
  cover : ∀ k, 0 < d k → ∃ j, label j = k
  crossing_positive : ∀ i, 0 < d (label (.inl i))
  buffer : ℕ
  pays : buffer ≤ ∑ j : Fin m, d (label (.inr j))
  crossRoom : ∀ i : Fin n,
    (∑ j : Fin n, d (label (.inl j)))+(∑ j : Fin m, d (label (.inr j))) ≤
      (pool (label (.inl i))).card+i.val+buffer
  alignRoom : ∀ i : Fin m,
    (∑ j : Fin n, d (label (.inl j)))+(∑ j : Fin m, d (label (.inr j))) ≤
      (pool (label (.inr i))).card

/-- Lift the actual leaf sets back to the original core labels, without
    repeating a label or assuming that incoming/outgoing support matches. -/
theorem priority_wing_allocate {n m : ℕ} {d : K → ℕ} {pool : K → Finset V}
    (W : PriorityWing n m d pool) :
    ∃ picks : K → Finset V, (∀ k, picks k ⊆ pool k ∧ (picks k).card = d k) ∧
      Pairwise (fun i j => Disjoint (picks i) (picks j)) := by
  classical
  obtain ⟨C,U,hC,hU,dC,dU,dCU⟩ := allocate_crossings_then_aligned n m
    (fun i => d (W.label (.inl i))) (fun i => d (W.label (.inr i)))
    (fun i => pool (W.label (.inl i))) (fun i => pool (W.label (.inr i)))
    W.buffer W.pays W.crossing_positive W.crossRoom W.alignRoom
  let assigned : Fin n ⊕ Fin m → Finset V := Sum.elim C U
  have info (j : Fin n ⊕ Fin m) :
      assigned j ⊆ pool (W.label j) ∧ (assigned j).card = d (W.label j) := by
    cases j with
    | inl i => exact hC i
    | inr i => exact hU i
  have dis : Pairwise (fun i j => Disjoint (assigned i) (assigned j)) := by
    intro i j ne
    cases i with
    | inl i =>
      cases j with
      | inl j => exact dC (fun h => ne (congrArg Sum.inl h))
      | inr j => exact dCU i j
    | inr i =>
      cases j with
      | inl j => exact (dCU j i).symm
      | inr j => exact dU (fun h => ne (congrArg Sum.inr h))
  let represented (k : K) := ∃ j, W.label j = k
  let picks (k : K) : Finset V :=
    if h : represented k then assigned (Classical.choose h) else ∅
  have repr (j : Fin n ⊕ Fin m) : represented (W.label j) := ⟨j,rfl⟩
  have picks_eq (j : Fin n ⊕ Fin m) : picks (W.label j) = assigned j := by
    have he : Classical.choose (repr j) = j :=
      W.label.injective (Classical.choose_spec (repr j))
    change (if h : represented (W.label j) then assigned (Classical.choose h) else ∅) = _
    rw [dif_pos (repr j),he]
  refine ⟨picks,?_,?_⟩
  · intro k
    by_cases h : represented k
    · obtain ⟨j,rfl⟩ := h
      rw [picks_eq]
      exact info j
    · have hd : d k = 0 := by
        by_contra no
        exact h (W.cover k (by omega))
      simp [picks,h,hd]
  · intro i j ne
    by_cases hi : represented i
    · obtain ⟨p,rfl⟩ := hi
      by_cases hj : represented j
      · obtain ⟨q,rfl⟩ := hj
        rw [picks_eq,picks_eq]
        exact dis (fun h => ne (congrArg W.label h))
      · simp [picks,hj]
    · simp [picks,hi]

/-- Arc-level completion of an actual labeled core using the two signed
    ordered leaf plans. Only core placement and the real pool quotas are
    premises; all distinct leaf choices are produced by this theorem. -/
theorem attach_ranked_aligned_wings
    (A : V → V → Prop) (B : K → K → Prop) (host left right : Finset V)
    (f : K ↪ V) (hostCore : ∀ k, f k ∈ host)
    (coreArc : ∀ j k, B j k → A (f j) (f k))
    (dIn dOut : K → ℕ) (iPool oPool : K → Finset V)
    (nI mI nO mO : ℕ)
    (wi : PriorityWing nI mI dIn iPool) (wo : PriorityWing nO mO dOut oPool)
    (separate : Disjoint left right)
    (li : ∀ k, iPool k ⊆ left) (ro : ∀ k, oPool k ⊆ right)
    (lf : ∀ k, f k ∉ left) (rf : ∀ k, f k ∉ right)
    (lc : ∀ k z, z ∈ iPool k → z ∈ host ∧ A z (f k))
    (rc : ∀ k z, z ∈ oPool k → z ∈ host ∧ A (f k) z) :
    ∃ e : WingVertex dIn dOut ↪ ↥host,
      ∀ u v, WingArc B dIn dOut u v → A (e u).val (e v).val := by
  obtain ⟨I,hi,di⟩ := priority_wing_allocate wi
  obtain ⟨O,ho,doo⟩ := priority_wing_allocate wo
  have apart (j k : K) : Disjoint (I j) (O k) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    exact Finset.disjoint_left.mp separate (li j ((hi j).1 hz)) (ro k ((ho k).1 hw))
  have W : AttachmentWitness A B host dIn dOut :=
    ⟨f,I,O,hostCore,coreArc,(fun k => (hi k).2),(fun k => (ho k).2),
      (fun k z hz => lc k z ((hi k).1 hz)),
      (fun k z hz => rc k z ((ho k).1 hz)),
      di,doo,apart,
      (fun j k h => lf j (li k ((hi k).1 h))),
      (fun j k h => rf j (ro k ((ho k).1 h)))⟩
  exact W.toEmbedding

/-- Doubled median feedback and the exact used-seat count imply
    the rank deficit at an incoming crossing. The aligned-leaf proof
    pays the extra unit of deficit with its positive aligned buffer. -/
theorem incoming_crossing_rank (I a b j r D available : ℕ)
    (hr : 2*a+2*j-2 ≥ r) (hj : 0 < j) (ha : 0 < a)
    (feedback : 2*I+r ≤ 2*D)
    (loss : D ≤ available+(r-(2*a-1))+a)
    (after_center : 2*a-1 ≤ r) :
    I ≤ available+j := by omega

/-- The outgoing crossing deficit, in the mirrored one-based order.
    These equations are for actual pool cardinalities after deleting
    exactly the occupied vertices on the wrong side. -/
theorem outgoing_crossing_rank (O a b i ℓ D available : ℕ)
    (hi : 0 < i) (ha : 0 < a) (hb : 0 < b)
    (pos : 2*i-2 ≤ ℓ) (before_center : ℓ ≤ 2*a-1)
    (feedback : 2*O+(2*(a+b)-1-ℓ) ≤ 2*D)
    (loss : D ≤ available+((2*a-1)-ℓ)+b) :
    O ≤ available+(a-i) := by omega

#print axioms Sumner.DiameterFour.allocate_crossings_then_aligned
#print axioms Sumner.DiameterFour.priority_wing_allocate
#print axioms Sumner.DiameterFour.attach_ranked_aligned_wings
#print axioms Sumner.DiameterFour.incoming_crossing_rank
#print axioms Sumner.DiameterFour.outgoing_crossing_rank

end Sumner.DiameterFour
