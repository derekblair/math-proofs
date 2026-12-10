import MathProofs.PosetSharedMiddle.Imposed

/-!
# Imposing a chain of comparisons: the charge bound

Let `a₀, a₁, …, a_k` be anchors in a finite poset such that `a₀ ≺ a₁ ≺ ⋯ ≺ a_k` is
feasible. PR #318 imposes the comparisons `aᵢ ≺ aᵢ₊₁` from left to right and applies
the directional bound of PR #122 at each step, in the closure of the comparisons imposed
so far. The step `aᵢ ≺ aᵢ₊₁` charges its upper group to `aᵢ` (`oᵢ`, "out") and its lower
group to `aᵢ₊₁` (`nᵢ₊₁`, "in").

`chain_count` is the resulting inequality:

  `#ext ≤ #{a₀ ≺ ⋯ ≺ a_k} · ∏_{i<k} C(oᵢ + nᵢ₊₁, nᵢ₊₁)`,  with `nᵢ + oᵢ ≤ π(aᵢ)`.

The budget `nᵢ + oᵢ ≤ π(aᵢ)` holds for an interior anchor because the incoming group lies
below `aᵢ` once `aᵢ₋₁ ≺ aᵢ` is imposed. The outgoing group must still be incomparable with
`aᵢ`, so the two groups are disjoint (`Imposed.incompDeg_up_b_add_le`). A comparison that
already holds costs nothing.
-/

namespace PosetSharedMiddle

universe u

open PosetFiber

section Groups

variable {α : Type u} [PartialOrder α]

/-- When `a ≺ b` is imposed on incomparable `a, b`, the upper group is incomparable with
`a`. -/
theorem groupA_incomp {a b z : α} (hba : ¬ b ≤ a) (hab : ¬ a < b) (hz : groupA b a z) :
    Incomp a z := by
  rcases hz with rfl | ⟨hbz, haz⟩
  · exact ⟨fun hle => hab (lt_of_le_of_ne hle fun e => hba (e ▸ le_rfl)), hba⟩
  · refine ⟨fun hle => ?_, fun hza => hba (hbz.le.trans hza)⟩
    rcases hle.lt_or_eq with hlt | rfl
    · exact haz hlt
    · exact hba hbz.le

/-- When `a ≺ b` is imposed on incomparable `a, b`, the lower group lies below `a` and is
incomparable with `b`. -/
theorem groupB_le_incomp {a b z : α} (hba : ¬ b ≤ a) (hab : ¬ a < b) (hz : groupB b a z) :
    z ≤ a ∧ Incomp b z := by
  rcases hz with rfl | ⟨hza, hzb⟩
  · exact ⟨le_rfl, hba, fun hle => hab (lt_of_le_of_ne hle fun e => hba (e ▸ le_rfl))⟩
  · refine ⟨hza.le, fun hbz => hba (hbz.trans hza.le), fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | rfl
    · exact hzb hlt
    · exact hba hza.le

omit [PartialOrder α] in
variable [PartialOrder α] [Fintype α] in
theorem card_groupA_le {a b : α} (hba : ¬ b ≤ a) (hab : ¬ a < b) :
    Nat.card {z : α // groupA b a z} ≤ incompDeg a := by
  unfold incompDeg
  refine Nat.card_le_card_of_injective
    (fun z => (⟨z.1, groupA_incomp hba hab z.2⟩ : {z : α // Incomp a z})) ?_
  intro z₁ z₂ e
  have e' := congrArg Subtype.val e
  exact Subtype.ext e'

omit [PartialOrder α] in
variable [PartialOrder α] [Fintype α] in
theorem card_groupB_le {a b : α} (hba : ¬ b ≤ a) (hab : ¬ a < b) :
    Nat.card {z : α // groupB b a z} ≤ Nat.card {w : α // w ≤ a ∧ Incomp b w} := by
  refine Nat.card_le_card_of_injective
    (fun z => (⟨z.1, groupB_le_incomp hba hab z.2⟩ : {w : α // w ≤ a ∧ Incomp b w})) ?_
  intro z₁ z₂ e
  have e' := congrArg Subtype.val e
  exact Subtype.ext e'

end Groups

/-- The charge bound for a feasible chain of anchors (see the module docstring). -/
theorem chain_count : ∀ (k : ℕ) {β : Type u} [PartialOrder β] [Fintype β] (l : List β),
    l.length = k → (∃ L : LinExt β, l.IsChain L.Before) →
    ∃ n o : ℕ → ℕ, (∀ i (hi : i < l.length), n i + o i ≤ incompDeg l[i]) ∧
      Nat.card (LinExt β) ≤ Nat.card {L : LinExt β // l.IsChain L.Before} *
        ∏ i ∈ Finset.range (k - 1), (o i + n (i + 1)).choose (n (i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro β _ _ l hl _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    refine ⟨fun _ => 0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have hall : Nat.card {L : LinExt β // ([] : List β).IsChain L.Before} =
        Nat.card (LinExt β) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => List.isChain_nil)
    rw [hall]
    simp
  | succ k ih =>
    intro β _ _ l hl hfeas
    obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
      cases l with
      | nil => exact absurd hl (by simp)
      | cons a t => exact ⟨a, t, rfl⟩
    have ht : t.length = k := by simpa using hl
    cases t with
    | nil =>
      refine ⟨fun _ => 0, fun _ => 0, fun i hi => Nat.zero_le _, ?_⟩
      subst ht
      have hall : Nat.card {L : LinExt β // [a].IsChain L.Before} = Nat.card (LinExt β) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => List.isChain_singleton a)
      rw [hall]
      simp
    | cons b rest =>
      obtain ⟨L₀, hL₀⟩ := hfeas
      rw [List.isChain_cons_cons] at hL₀
      have hba : ¬ b ≤ a := LinExt.not_le_of_before hL₀.1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨rest.length, by simpa using ht.symm⟩
      have hprod : ∀ g : ℕ → ℕ, ∏ i ∈ Finset.range (k' + 1 + 1 - 1), g i =
          (∏ i ∈ Finset.range (k' + 1 - 1), g (i + 1)) * g 0 := by
        intro g
        simp only [Nat.add_sub_cancel]
        exact Finset.prod_range_succ' g k'
      by_cases hlt : a < b
      · -- The comparison `a ≺ b` already holds: no charge.
        obtain ⟨n', o', hcon, hcount⟩ := ih (b :: rest) ht ⟨L₀, hL₀.2⟩
        refine ⟨fun j => match j with | 0 => 0 | 1 => 0 | j + 2 => n' (j + 1),
          fun j => match j with | 0 => 0 | j + 1 => o' j, ?_, ?_⟩
        · intro i hi
          match i, hi with
          | 0, _ => exact Nat.zero_le _
          | 1, _ =>
            have h0 : n' 0 + o' 0 ≤ incompDeg b := hcon 0 (by simp)
            show 0 + o' 0 ≤ incompDeg b
            omega
          | j + 2, hj =>
            have hj' : j < rest.length := by simp at hj; omega
            have h1 : n' (j + 1) + o' (j + 1) ≤ incompDeg rest[j] :=
              hcon (j + 1) (by simpa using hj)
            exact h1
        · have hsame : Nat.card {L : LinExt β // (a :: b :: rest).IsChain L.Before} =
              Nat.card {L : LinExt β // (b :: rest).IsChain L.Before} := by
            apply Nat.card_congr
            refine Equiv.subtypeEquivRight fun L => ?_
            rw [List.isChain_cons_cons]
            exact ⟨And.right, fun h => ⟨L.before_of_lt hlt, h⟩⟩
          rw [hprod, hsame]
          simpa using hcount
      · -- Impose `a ≺ b` and recurse in the closure.
        let Q := Imposed a b hba
        have hfeasQ : ∃ L : LinExt Q, ((b :: rest).map Imposed.up).IsChain L.Before := by
          refine ⟨Imposed.lift L₀ hL₀.1, ?_⟩
          rw [List.isChain_map]
          exact hL₀.2
        obtain ⟨n', o', hcon, hcount⟩ :=
          ih ((b :: rest).map (Imposed.up (h := hba))) (by simpa using ht) hfeasQ
        have hchainQ : Nat.card {L : LinExt Q // ((b :: rest).map Imposed.up).IsChain L.Before} =
            Nat.card {L : LinExt β // (a :: b :: rest).IsChain L.Before} := by
          have h1 : Nat.card {L : LinExt Q // ((b :: rest).map Imposed.up).IsChain L.Before} =
              Nat.card {L : LinExt Q // (b :: rest).IsChain (Imposed.down L).Before} := by
            apply Nat.card_congr
            refine Equiv.subtypeEquivRight fun L => ?_
            rw [List.isChain_map]
            rfl
          rw [h1, Imposed.card_imposed_eq (fun L => (b :: rest).IsChain L.Before)]
          apply Nat.card_congr
          refine Equiv.subtypeEquivRight fun L => ?_
          rw [List.isChain_cons_cons]
        have hQ : Nat.card (LinExt Q) = Nat.card {L : LinExt β // L.Before a b} :=
          Imposed.card_linExt_imposed
        have hdir := card_le_before_mul_choose (α := β) hba
        set nA := Nat.card {z : β // groupA b a z}
        set nB := Nat.card {z : β // groupB b a z}
        have hA : nA ≤ incompDeg a := card_groupA_le hba hlt
        have hB : nB + incompDeg (Imposed.up b : Q) ≤ incompDeg b :=
          (Nat.add_le_add_right (card_groupB_le hba hlt) _).trans
            ((Nat.add_comm _ _).le.trans Imposed.incompDeg_up_b_add_le)
        refine ⟨fun j => match j with | 0 => 0 | 1 => nB | j + 2 => n' (j + 1),
          fun j => match j with | 0 => nA | j + 1 => o' j, ?_, ?_⟩
        · intro i hi
          match i, hi with
          | 0, _ => simpa using hA
          | 1, _ =>
            have h0 := hcon 0 (by simp)
            simp only [List.getElem_map, List.getElem_cons_zero] at h0
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            omega
          | j + 2, hj =>
            have hj' : j + 1 < ((b :: rest).map (Imposed.up (h := hba))).length := by
              simpa using hj
            have h0 := hcon (j + 1) hj'
            simp only [List.getElem_map] at h0
            have hdeg := Imposed.incompDeg_up_le (h := hba) (b :: rest)[j + 1]
            simp only [List.getElem_cons_succ] at h0 hdeg ⊢
            omega
        · rw [hprod]
          calc Nat.card (LinExt β)
              ≤ Nat.card {L : LinExt β // L.Before a b} * (nA + nB).choose nB := hdir
            _ = Nat.card (LinExt Q) * (nA + nB).choose nB := by rw [hQ]
            _ ≤ (Nat.card {L : LinExt Q // ((b :: rest).map Imposed.up).IsChain L.Before} *
                  ∏ i ∈ Finset.range (k' + 1 - 1), (o' i + n' (i + 1)).choose (n' (i + 1))) *
                  (nA + nB).choose nB := Nat.mul_le_mul_right _ hcount
            _ = Nat.card {L : LinExt β // (a :: b :: rest).IsChain L.Before} *
                  ((∏ i ∈ Finset.range (k' + 1 - 1), (o' i + n' (i + 1)).choose (n' (i + 1))) *
                  (nA + nB).choose nB) := by rw [hchainQ, Nat.mul_assoc]

end PosetSharedMiddle
