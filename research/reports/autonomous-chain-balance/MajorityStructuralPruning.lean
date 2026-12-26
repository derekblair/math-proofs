import Mathlib
namespace MajorityStructural

/-- An injection from forward extensions outside a blocker event into the
reverse extensions is incompatible with two strict-majority events. -/
theorem blocker_contradiction {α : Type*} [Fintype α] [DecidableEq α]
    (F R Bad : Finset α)
    (hpartition : F.card + R.card = Fintype.card α)
    (hrev : 3 * R.card < Fintype.card α)
    (hbad : 3 * Bad.card < Fintype.card α)
    (hgood : (F \ Bad).card ≤ R.card) : False := by
  have hsplit : (F \ Bad).card + (F ∩ Bad).card = F.card := by
    exact Finset.card_sdiff_add_card_inter _ _
  have hle : (F ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- No blockers: swapping all forward extensions into reverses contradicts
a strict majority orientation. -/
theorem no_blocker_contradiction {α : Type*} [Fintype α]
    (F R : Finset α) (hpartition : F.card + R.card = Fintype.card α)
    (hrev : 3 * R.card < Fintype.card α)
    (hswap : F.card ≤ R.card) : False := by omega

#print axioms blocker_contradiction
#print axioms no_blocker_contradiction
/-- Swapping the ranks of incomparable elements is legal when all predecessors
of j precede i and all successors of i follow j. -/
theorem swap_legal {V : Type*} [DecidableEq V] {n : ℕ}
    (r : V → V → Prop) (rank : V ≃ Fin n) {i j : V}
    (hij : i ≠ j) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hlegal : ∀ a b, r a b → rank a < rank b)
    (hforward : rank i < rank j)
    (hpred : ∀ a, r a j → rank a < rank i)
    (hsucc : ∀ b, r i b → rank j < rank b) :
    ∀ a b, r a b → (Equiv.swap i j).trans rank a < (Equiv.swap i j).trans rank b := by
  intro a b hab
  have habne : a ≠ b := by
    intro he
    subst b
    exact (lt_irrefl _ (hlegal a a hab))
  by_cases ha : a = i
  · subst a
    have hbi : b ≠ i := Ne.symm habne
    have hbj : b ≠ j := fun h => hnij (h ▸ hab)
    simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hbi hbj] using hsucc b hab
  · by_cases haj : a = j
    · subst a
      have hbi : b ≠ i := fun h => hnji (h ▸ hab)
      have hbj : b ≠ j := Ne.symm habne
      simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hbi hbj] using lt_trans hforward (hlegal j b hab)
    · by_cases hb : b = i
      · subst b
        simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha haj] using lt_trans (hlegal a i hab) hforward
      · by_cases hbj : b = j
        · subst b
          simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha haj] using hpred a hab
        · simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha haj,
            Equiv.swap_apply_of_ne_of_ne hb hbj] using hlegal a b hab

theorem swap_rank_involution {V : Type*} [DecidableEq V] {n : ℕ}
    (rank : V ≃ Fin n) (i j : V) :
    (Equiv.swap i j).trans ((Equiv.swap i j).trans rank) = rank := by
  ext a
  simp [Equiv.trans_apply]

#print axioms swap_legal
#print axioms swap_rank_involution
theorem one_pred_blocker_swap {V : Type*} [DecidableEq V] {n : ℕ}
    (r : V → V → Prop) (rank : V ≃ Fin n) {i j z : V}
    (hij : i ≠ j) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hlegal : ∀ a b, r a b → rank a < rank b)
    (hforward : rank i < rank j)
    (hbefore : rank z < rank i)
    (hpred : ∀ a, r a j → r a i ∨ a = z ∨ r a z)
    (hsucc : ∀ b, r i b → r j b) :
    ∀ a b, r a b → (Equiv.swap i j).trans rank a < (Equiv.swap i j).trans rank b := by
  apply swap_legal r rank hij hnij hnji hlegal hforward
  · intro a ha
    rcases hpred a ha with ha' | ha' | ha'
    · exact hlegal a i ha'
    · simpa [ha'] using hbefore
    · exact lt_trans (hlegal a z ha') hbefore
  · exact fun b hb => hlegal j b (hsucc b hb)

theorem one_succ_blocker_swap {V : Type*} [DecidableEq V] {n : ℕ}
    (r : V → V → Prop) (rank : V ≃ Fin n) {i j z : V}
    (hij : i ≠ j) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hlegal : ∀ a b, r a b → rank a < rank b)
    (hforward : rank i < rank j)
    (hafter : rank j < rank z)
    (hpred : ∀ a, r a j → r a i)
    (hsucc : ∀ b, r i b → r j b ∨ b = z ∨ r z b) :
    ∀ a b, r a b → (Equiv.swap i j).trans rank a < (Equiv.swap i j).trans rank b := by
  apply swap_legal r rank hij hnij hnji hlegal hforward
  · exact fun a ha => hlegal a i (hpred a ha)
  · intro b hb
    rcases hsucc b hb with hb' | hb' | hb'
    · exact hlegal j b hb'
    · simpa [hb'] using hafter
    · exact lt_trans hafter (hlegal z b hb')

#print axioms one_pred_blocker_swap
#print axioms one_succ_blocker_swap
theorem swap_count_bound {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (r : V → V → Prop) (E F R Bad : Finset (V ≃ Fin n)) {i j : V}
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i)
    (hcomplete : ∀ q : V ≃ Fin n, (∀ a b, r a b → q a < q b) → q ∈ E)
    (hgood : ∀ q ∈ F, q ∉ Bad →
      ∀ a b, r a b → (Equiv.swap i j).trans q a < (Equiv.swap i j).trans q b) :
    (F \ Bad).card ≤ R.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun q => (Equiv.swap i j).trans q)
  · intro q hq
    have hm := Finset.mem_sdiff.mp (show q ∈ F \ Bad from hq)
    apply (hR _).2
    refine ⟨hcomplete _ (hgood q hm.1 hm.2), ?_⟩
    simpa [Equiv.trans_apply] using (hF q).1 hm.1 |>.2
  · intro q hq s hs he
    have h := congrArg (fun t : V ≃ Fin n => (Equiv.swap i j).trans t) he
    simpa [swap_rank_involution] using h

theorem strict_counterexample_blocker_impossible {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (r : V → V → Prop) (E F R Bad : Finset (V ≃ Fin n)) {i j : V}
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i)
    (hcomplete : ∀ q : V ≃ Fin n, (∀ a b, r a b → q a < q b) → q ∈ E)
    (hpartition : F.card + R.card = E.card)
    (hrev : 3 * R.card < E.card)
    (hbad : 3 * Bad.card < E.card)
    (hgood : ∀ q ∈ F, q ∉ Bad →
      ∀ a b, r a b → (Equiv.swap i j).trans q a < (Equiv.swap i j).trans q b) : False := by
  have h := swap_count_bound r E F R Bad hF hR hcomplete hgood
  have hsplit : (F \ Bad).card + (F ∩ Bad).card = F.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hle : (F ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
  omega

#print axioms swap_count_bound
#print axioms strict_counterexample_blocker_impossible
theorem predecessor_rule {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (r : V → V → Prop) (E F R Bad : Finset (V ≃ Fin n)) {i j z : V}
    (hij : i ≠ j) (hzi : z ≠ i) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hE : ∀ q, q ∈ E ↔ ∀ a b, r a b → q a < q b)
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i)
    (hBad : ∀ q, q ∈ Bad ↔ q ∈ E ∧ q i < q z)
    (hpartition : F.card + R.card = E.card)
    (hrev : 3 * R.card < E.card) (hbad : 3 * Bad.card < E.card)
    (hpred : ∀ a, r a j → r a i ∨ a = z ∨ r a z)
    (hsucc : ∀ b, r i b → r j b) : False := by
  apply strict_counterexample_blocker_impossible r E F R Bad hF hR (fun q => (hE q).2) hpartition hrev hbad
  intro q hq hnot
  have hf := (hF q).1 hq
  have hbefore : q z < q i := lt_of_le_of_ne (le_of_not_gt (fun h => hnot ((hBad q).2 ⟨hf.1,h⟩))) (fun h => hzi (q.injective h))
  exact one_pred_blocker_swap r q hij hnij hnji ((hE q).1 hf.1) hf.2 hbefore hpred hsucc

theorem successor_rule {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (r : V → V → Prop) (E F R Bad : Finset (V ≃ Fin n)) {i j z : V}
    (hij : i ≠ j) (hjz : j ≠ z) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hE : ∀ q, q ∈ E ↔ ∀ a b, r a b → q a < q b)
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i)
    (hBad : ∀ q, q ∈ Bad ↔ q ∈ E ∧ q z < q j)
    (hpartition : F.card + R.card = E.card)
    (hrev : 3 * R.card < E.card) (hbad : 3 * Bad.card < E.card)
    (hpred : ∀ a, r a j → r a i)
    (hsucc : ∀ b, r i b → r j b ∨ b = z ∨ r z b) : False := by
  apply strict_counterexample_blocker_impossible r E F R Bad hF hR (fun q => (hE q).2) hpartition hrev hbad
  intro q hq hnot
  have hf := (hF q).1 hq
  have hafter : q j < q z := lt_of_le_of_ne (le_of_not_gt (fun h => hnot ((hBad q).2 ⟨hf.1,h⟩))) (fun h => hjz (q.injective h))
  exact one_succ_blocker_swap r q hij hnij hnji ((hE q).1 hf.1) hf.2 hafter hpred hsucc

theorem no_blocker_rule {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (r : V → V → Prop) (E F R : Finset (V ≃ Fin n)) {i j : V}
    (hij : i ≠ j) (hnij : ¬ r i j) (hnji : ¬ r j i)
    (hE : ∀ q, q ∈ E ↔ ∀ a b, r a b → q a < q b)
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i)
    (hpartition : F.card + R.card = E.card)
    (hrev : 3 * R.card < E.card)
    (hpred : ∀ a, r a j → r a i) (hsucc : ∀ b, r i b → r j b) : False := by
  apply strict_counterexample_blocker_impossible r E F R ∅ hF hR (fun q => (hE q).2) hpartition hrev
  · simpa only [Finset.card_empty, Nat.mul_zero] using (show 0 < E.card by omega)
  · intro q hq _
    have hf := (hF q).1 hq
    have hl := (hE q).1 hf.1
    exact swap_legal r q hij hnij hnji hl hf.2 (fun a ha => hl a i (hpred a ha)) (fun b hb => hl j b (hsucc b hb))

#print axioms predecessor_rule
#print axioms successor_rule
#print axioms no_blocker_rule
theorem forward_reverse_partition {V : Type*} [DecidableEq V] {n : ℕ} [DecidableEq (V ≃ Fin n)]
    (E F R : Finset (V ≃ Fin n)) {i j : V} (hij : i ≠ j)
    (hF : ∀ q, q ∈ F ↔ q ∈ E ∧ q i < q j)
    (hR : ∀ q, q ∈ R ↔ q ∈ E ∧ q j < q i) :
    F.card + R.card = E.card := by
  have hd : Disjoint F R := Finset.disjoint_left.mpr (by
    intro q hf hr
    exact lt_asymm ((hF q).1 hf).2 ((hR q).1 hr).2)
  have hu : F ∪ R = E := by
    ext q
    simp only [Finset.mem_union, hF, hR]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hq
      rcases lt_or_gt_of_ne (fun h => hij (q.injective h)) with hlt|hgt
      · exact Or.inl ⟨hq,hlt⟩
      · exact Or.inr ⟨hq,hgt⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

#print axioms forward_reverse_partition
end MajorityStructural
