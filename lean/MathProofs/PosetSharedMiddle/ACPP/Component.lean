import MathProofs.PosetSharedMiddle.ACPP.Defs
import MathProofs.PosetSharedMiddle.ACPP.Swap

/-!
# Reduction to a connected incomparability graph (ACPP v2, §4)

ACPP v2, §4: "We may assume without loss of generality that the incomparability graph `G(P)`
is connected. Indeed, the conclusion for `P` follows from that for the subposet induced by
any connected component with at least two vertices, since comparison probabilities within a
component are unchanged."

A *block* is a set `K` of elements such that every element outside `K` lies below all of `K`
or above all of `K` (`IsBlock`). The vertex set of a connected component of `G(P)` is a block
(`isBlock_componentFinset`). In every linear extension a block occupies the same interval of
positions, and a linear extension of `P` is the same as a linear extension of the block
together with the positions of the other elements (`blockRestrict`, `blockReplace`). So the
uniform linear extension of `P`, restricted to the block, is uniform
(`prob_blockRestrict`), and comparison probabilities inside the block are those of the
subposet (`prob_before_block`). Hence `δ(P[K]) ≤ δ(P)` (`balance_le_of_isBlock`), and
`ACPPParametricConnected` implies `ACPPParametric` (`acppParametric_of_connected`).
-/

namespace PosetSharedMiddle

open Finset

universe u

section Block

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- `K` is a block: every element outside `K` lies below all of `K` or above all of `K`. -/
def IsBlock (K : Finset α) : Prop :=
  ∀ w ∉ K, (∀ c ∈ K, w < c) ∨ (∀ c ∈ K, c < w)

open Classical in
/-- The elements outside `K` that lie below all of `K`. -/
noncomputable def blockBelow (K : Finset α) : Finset α :=
  univ.filter fun w => w ∉ K ∧ ∀ c ∈ K, w < c

open Classical in
/-- The elements outside `K` that lie above all of `K`. -/
noncomputable def blockAbove (K : Finset α) : Finset α :=
  univ.filter fun w => w ∉ K ∧ ∀ c ∈ K, c < w

variable {K : Finset α}

open Classical in
theorem mem_blockBelow {w : α} : w ∈ blockBelow K ↔ w ∉ K ∧ ∀ c ∈ K, w < c := by
  unfold blockBelow
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

open Classical in
theorem mem_blockAbove {w : α} : w ∈ blockAbove K ↔ w ∉ K ∧ ∀ c ∈ K, c < w := by
  unfold blockAbove
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem disjoint_blockBelow : Disjoint (blockBelow K) K := by
  rw [Finset.disjoint_left]
  intro w hw hwK
  exact (mem_blockBelow.1 hw).1 hwK

theorem blockBelow_card_add_le : (blockBelow K).card + K.card ≤ Fintype.card α := by
  classical
  rw [← card_union_of_disjoint disjoint_blockBelow]
  exact card_le_univ _

/-- A block element is preceded by every element below the block. -/
theorem block_pos_ge (L : LinExt α) {c : α} (hc : c ∈ K) :
    (blockBelow K).card ≤ (L.1 c : ℕ) := by
  classical
  rw [← card_before_eq L c]
  apply card_le_card
  intro w hw
  rw [mem_filter]
  exact ⟨mem_univ _, L.before_of_lt ((mem_blockBelow.1 hw).2 c hc)⟩

/-- A block element is preceded only by elements below the block and other block
elements. -/
theorem block_pos_lt (hK : IsBlock K) (L : LinExt α) {c : α} (hc : c ∈ K) :
    (L.1 c : ℕ) < (blockBelow K).card + K.card := by
  classical
  rw [← card_before_eq L c]
  have hsub : (univ.filter fun w => L.Before w c) ⊆ (blockBelow K ∪ K).erase c := by
    intro w hw
    rw [mem_filter] at hw
    rw [mem_erase, mem_union]
    refine ⟨fun h => L.before_irrefl c (h ▸ hw.2), ?_⟩
    by_cases hwK : w ∈ K
    · exact Or.inr hwK
    · rcases hK w hwK with h | h
      · exact Or.inl (mem_blockBelow.2 ⟨hwK, h⟩)
      · exact absurd (L.before_of_lt (h c hc)) (LinExt.before_asymm hw.2)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_union_right _ hc), card_union_of_disjoint disjoint_blockBelow]
    at hcard
  have := card_pos.2 ⟨c, hc⟩
  omega

/-- An element below the block is preceded only by elements below the block. -/
theorem block_pos_below (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α) {w : α}
    (hw : w ∈ blockBelow K) : (L.1 w : ℕ) < (blockBelow K).card := by
  classical
  rw [← card_before_eq L w]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨w, hw, ?_⟩
    rw [mem_filter]
    exact fun h => L.before_irrefl w h.2
  · intro u hu
    rw [mem_filter] at hu
    have huK : u ∉ K := fun huK =>
      LinExt.before_asymm hu.2 (L.before_of_lt ((mem_blockBelow.1 hw).2 u huK))
    rcases hK u huK with h | h
    · exact mem_blockBelow.2 ⟨huK, h⟩
    · obtain ⟨c, hc⟩ := hKne
      exact absurd (L.before_of_lt (((mem_blockBelow.1 hw).2 c hc).trans (h c hc)))
        (LinExt.before_asymm hu.2)

/-- An element above the block is preceded by every element below or in the block. -/
theorem block_pos_above (hKne : K.Nonempty) (L : LinExt α) {w : α}
    (hw : w ∈ blockAbove K) : (blockBelow K).card + K.card ≤ (L.1 w : ℕ) := by
  classical
  rw [← card_before_eq L w, ← card_union_of_disjoint disjoint_blockBelow]
  apply card_le_card
  intro u hu
  rw [mem_union] at hu
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rcases hu with hu | hu
  · obtain ⟨c, hc⟩ := hKne
    exact L.before_of_lt (((mem_blockBelow.1 hu).2 c hc).trans ((mem_blockAbove.1 hw).2 c hc))
  · exact L.before_of_lt ((mem_blockAbove.1 hw).2 u hu)

/-- An element outside the block is not placed in the block's interval of positions. -/
theorem block_pos_not_mem (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α) {w : α}
    (hw : w ∉ K) :
    (L.1 w : ℕ) < (blockBelow K).card ∨ (blockBelow K).card + K.card ≤ (L.1 w : ℕ) := by
  rcases hK w hw with h | h
  · exact Or.inl (block_pos_below hK hKne L (mem_blockBelow.2 ⟨hw, h⟩))
  · exact Or.inr (block_pos_above hKne L (mem_blockAbove.2 ⟨hw, h⟩))

/-- The position of a block element within the block. -/
noncomputable def blockRestrictFun (hK : IsBlock K) (L : LinExt α) (c : K) :
    Fin (Fintype.card K) :=
  ⟨(L.1 c.1 : ℕ) - (blockBelow K).card, by
    have h1 := block_pos_ge L c.2
    have h2 := block_pos_lt hK L c.2
    have h3 := Fintype.card_coe K
    omega⟩

theorem blockRestrictFun_val (hK : IsBlock K) (L : LinExt α) (c : K) :
    (blockRestrictFun hK L c : ℕ) = (L.1 c.1 : ℕ) - (blockBelow K).card :=
  rfl

theorem blockRestrictFun_injective (hK : IsBlock K) (L : LinExt α) :
    Function.Injective (blockRestrictFun hK L) := by
  intro c c' h
  have h' := congrArg Fin.val h
  rw [blockRestrictFun_val, blockRestrictFun_val] at h'
  have h1 := block_pos_ge L c.2
  have h2 := block_pos_ge L c'.2
  have : (L.1 c.1 : ℕ) = L.1 c'.1 := by omega
  exact Subtype.ext (L.1.injective (Fin.ext this))

/-- The restriction of a linear extension of `α` to the block `K`. -/
noncomputable def blockRestrict (hK : IsBlock K) (L : LinExt α) : LinExt K :=
  ⟨Equiv.ofBijective (blockRestrictFun hK L)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨blockRestrictFun_injective hK L, (Fintype.card_fin _).symm⟩), by
    intro c c' hcc'
    show (blockRestrictFun hK L c : ℕ) < blockRestrictFun hK L c'
    rw [blockRestrictFun_val, blockRestrictFun_val]
    have h1 := block_pos_ge L c.2
    have h3 : (L.1 c.1 : ℕ) < L.1 c'.1 := L.2 hcc'
    omega⟩

theorem blockRestrict_val (hK : IsBlock K) (L : LinExt α) (c : K) :
    ((blockRestrict hK L).1 c : ℕ) = (L.1 c.1 : ℕ) - (blockBelow K).card :=
  rfl

theorem blockRestrict_before (hK : IsBlock K) (L : LinExt α) {a b : K} :
    (blockRestrict hK L).Before a b ↔ L.Before a.1 b.1 := by
  show ((blockRestrict hK L).1 a : ℕ) < (blockRestrict hK L).1 b ↔ (L.1 a.1 : ℕ) < L.1 b.1
  rw [blockRestrict_val, blockRestrict_val]
  have h1 := block_pos_ge L a.2
  have h2 := block_pos_ge L b.2
  omega

open Classical in
/-- Replace the block part of the linear extension `L` by the linear extension `M` of the
block. -/
noncomputable def blockReplaceFun (L : LinExt α) (M : LinExt K) (w : α) :
    Fin (Fintype.card α) :=
  if h : w ∈ K then
    ⟨(blockBelow K).card + (M.1 ⟨w, h⟩ : ℕ), by
      have h1 := (M.1 ⟨w, h⟩).isLt
      have h3 := Fintype.card_coe K
      have h2 := blockBelow_card_add_le (K := K)
      omega⟩
  else L.1 w

theorem blockReplaceFun_of_mem (L : LinExt α) (M : LinExt K) {w : α} (h : w ∈ K) :
    (blockReplaceFun L M w : ℕ) = (blockBelow K).card + (M.1 ⟨w, h⟩ : ℕ) := by
  unfold blockReplaceFun
  rw [dite_eq_left h]

theorem blockReplaceFun_of_not_mem (L : LinExt α) (M : LinExt K) {w : α} (h : w ∉ K) :
    blockReplaceFun L M w = L.1 w := by
  unfold blockReplaceFun
  rw [dite_eq_right h]

theorem blockReplaceFun_injective (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M : LinExt K) : Function.Injective (blockReplaceFun L M) := by
  intro w w' h
  have hM : ∀ c : K, (M.1 c : ℕ) < K.card := fun c => by
    have := (M.1 c).isLt
    have := Fintype.card_coe K
    omega
  by_cases hw : w ∈ K
  · by_cases hw' : w' ∈ K
    · have h' := congrArg Fin.val h
      rw [blockReplaceFun_of_mem L M hw, blockReplaceFun_of_mem L M hw'] at h'
      have : M.1 ⟨w, hw⟩ = M.1 ⟨w', hw'⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (M.1.injective this)
    · have h' := congrArg Fin.val h
      rw [blockReplaceFun_of_mem L M hw, blockReplaceFun_of_not_mem L M hw'] at h'
      have := hM ⟨w, hw⟩
      rcases block_pos_not_mem hK hKne L hw' with h2 | h2 <;> omega
  · by_cases hw' : w' ∈ K
    · have h' := congrArg Fin.val h
      rw [blockReplaceFun_of_not_mem L M hw, blockReplaceFun_of_mem L M hw'] at h'
      have := hM ⟨w', hw'⟩
      rcases block_pos_not_mem hK hKne L hw with h2 | h2 <;> omega
    · rw [blockReplaceFun_of_not_mem L M hw, blockReplaceFun_of_not_mem L M hw'] at h
      exact L.1.injective h

theorem blockReplaceFun_strictMono (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M : LinExt K) : StrictMono (blockReplaceFun L M) := by
  intro w w' hww'
  have hM : ∀ c : K, (M.1 c : ℕ) < K.card := fun c => by
    have := (M.1 c).isLt
    have := Fintype.card_coe K
    omega
  show (blockReplaceFun L M w : ℕ) < blockReplaceFun L M w'
  by_cases hw : w ∈ K
  · by_cases hw' : w' ∈ K
    · rw [blockReplaceFun_of_mem L M hw, blockReplaceFun_of_mem L M hw']
      have : (M.1 ⟨w, hw⟩ : ℕ) < M.1 ⟨w', hw'⟩ := M.2 (show (⟨w, hw⟩ : K) < ⟨w', hw'⟩ from hww')
      omega
    · rw [blockReplaceFun_of_mem L M hw, blockReplaceFun_of_not_mem L M hw']
      have := hM ⟨w, hw⟩
      rcases hK w' hw' with h | h
      · exact absurd (h w hw) (lt_asymm hww')
      · have := block_pos_above hKne L (mem_blockAbove.2 ⟨hw', h⟩)
        omega
  · by_cases hw' : w' ∈ K
    · rw [blockReplaceFun_of_not_mem L M hw, blockReplaceFun_of_mem L M hw']
      rcases hK w hw with h | h
      · have := block_pos_below hK hKne L (mem_blockBelow.2 ⟨hw, h⟩)
        omega
      · exact absurd (h w' hw') (lt_asymm hww')
    · rw [blockReplaceFun_of_not_mem L M hw, blockReplaceFun_of_not_mem L M hw']
      exact L.2 hww'

/-- The linear extension of `α` that agrees with `L` outside the block and with `M` on it. -/
noncomputable def blockReplace (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M : LinExt K) : LinExt α :=
  ⟨Equiv.ofBijective (blockReplaceFun L M)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨blockReplaceFun_injective hK hKne L M, (Fintype.card_fin _).symm⟩),
    blockReplaceFun_strictMono hK hKne L M⟩

theorem blockReplace_apply (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M : LinExt K) (w : α) : (blockReplace hK hKne L M).1 w = blockReplaceFun L M w :=
  rfl

theorem blockRestrict_blockReplace (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M : LinExt K) : blockRestrict hK (blockReplace hK hKne L M) = M := by
  refine LinExt.ext fun c => Fin.ext ?_
  rw [blockRestrict_val, blockReplace_apply, blockReplaceFun_of_mem L M c.2]
  simp

theorem blockReplace_blockReplace (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α)
    (M M' : LinExt K) :
    blockReplace hK hKne (blockReplace hK hKne L M) M' = blockReplace hK hKne L M' := by
  refine LinExt.ext fun w => ?_
  rw [blockReplace_apply, blockReplace_apply]
  by_cases hw : w ∈ K
  · exact Fin.ext (by rw [blockReplaceFun_of_mem _ _ hw, blockReplaceFun_of_mem _ _ hw])
  · rw [blockReplaceFun_of_not_mem _ _ hw, blockReplaceFun_of_not_mem _ _ hw,
      blockReplace_apply, blockReplaceFun_of_not_mem _ _ hw]

theorem blockReplace_blockRestrict (hK : IsBlock K) (hKne : K.Nonempty) (L : LinExt α) :
    blockReplace hK hKne L (blockRestrict hK L) = L := by
  refine LinExt.ext fun w => ?_
  rw [blockReplace_apply]
  by_cases hw : w ∈ K
  · refine Fin.ext ?_
    rw [blockReplaceFun_of_mem _ _ hw, blockRestrict_val]
    have := block_pos_ge L hw
    simp only
    omega
  · rw [blockReplaceFun_of_not_mem _ _ hw]

/-- **The restriction to a block is uniform.** For every event `E` on the linear extensions
of the block, the probability that the restriction of a uniform linear extension of `α` lies
in `E` is the probability of `E`. -/
theorem prob_blockRestrict (hK : IsBlock K) (hKne : K.Nonempty) (E : LinExt K → Prop) :
    prob (fun L : LinExt α => E (blockRestrict hK L)) = prob E := by
  obtain ⟨M₀⟩ := linExt_nonempty (α := K)
  obtain ⟨L₀⟩ := linExt_nonempty (α := α)
  let F := {L : LinExt α // blockRestrict hK L = M₀}
  have e : ∀ E' : LinExt K → Prop,
      {L : LinExt α // E' (blockRestrict hK L)} ≃ {M : LinExt K // E' M} × F := fun E' =>
    { toFun := fun L =>
        (⟨blockRestrict hK L.1, L.2⟩,
          ⟨blockReplace hK hKne L.1 M₀, blockRestrict_blockReplace hK hKne L.1 M₀⟩)
      invFun := fun p =>
        ⟨blockReplace hK hKne p.2.1 p.1.1, by
          rw [blockRestrict_blockReplace]
          exact p.1.2⟩
      left_inv := fun L => Subtype.ext (by
        show blockReplace hK hKne (blockReplace hK hKne L.1 M₀) (blockRestrict hK L.1) = L.1
        rw [blockReplace_blockReplace, blockReplace_blockRestrict])
      right_inv := fun p => by
        obtain ⟨⟨M, hM⟩, ⟨L, hL⟩⟩ := p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact blockRestrict_blockReplace hK hKne L M
        · show blockReplace hK hKne (blockReplace hK hKne L M) M₀ = L
          rw [blockReplace_blockReplace, ← hL, blockReplace_blockRestrict] }
  have hE := Nat.card_congr (e E)
  have hT := Nat.card_congr (e fun _ => True)
  have hTα : Nat.card {L : LinExt α // True} = Nat.card (LinExt α) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have hTK : Nat.card {M : LinExt K // True} = Nat.card (LinExt K) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have hFpos : 0 < Nat.card F := by
    have : Nonempty F :=
      ⟨⟨blockReplace hK hKne L₀ M₀, blockRestrict_blockReplace hK hKne L₀ M₀⟩⟩
    exact Nat.card_pos
  rw [Nat.card_prod] at hE hT
  rw [hTα, hTK] at hT
  unfold prob
  rw [hE, hT]
  have hF : (0 : ℝ) < Nat.card F := by exact_mod_cast hFpos
  push_cast
  rw [mul_div_mul_right _ _ hF.ne']

/-- Comparison probabilities inside a block are those of the subposet. -/
theorem prob_before_block (hK : IsBlock K) (hKne : K.Nonempty) (a b : K) :
    (prob fun M : LinExt K => M.Before a b) = prob fun L : LinExt α => L.Before a.1 b.1 := by
  rw [← prob_blockRestrict hK hKne (fun M : LinExt K => M.Before a b)]
  exact prob_congr fun L => blockRestrict_before hK L

/-- The balance constant of a block is at most that of the poset. -/
theorem balance_le_of_isBlock (hK : IsBlock K) (hKne : K.Nonempty)
    (hnc : ∃ x y : α, Incomp x y) : balance K ≤ balance α := by
  refine Real.iSup_le (fun p => ?_) (balance_pos hnc).le
  rw [prob_before_block hK hKne p.1.1 p.1.2, prob_before_block hK hKne p.1.2 p.1.1]
  exact le_balance fun h => p.2 (Subtype.ext h)

/-- A subposet has range at most that of the poset. -/
theorem isThin_finsetCoe {D : ℕ} (h : IsThin α D) (K : Finset α) : IsThin K D := by
  intro c
  refine le_trans ?_ (h c.1)
  unfold incompDeg
  exact Nat.card_le_card_of_injective
    (fun d : {d : K // Incomp c d} => (⟨d.1.1, d.2⟩ : {w : α // Incomp c.1 w}))
    (fun d d' hdd' => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hdd')))

end Block

section Component

variable {α : Type u} [PartialOrder α] [Fintype α]

open SimpleGraph

open Classical in
/-- The vertex set of a connected component of the incomparability graph. -/
noncomputable def componentFinset (C : (incompGraph α).ConnectedComponent) : Finset α :=
  univ.filter fun w => (incompGraph α).connectedComponentMk w = C

open Classical in
theorem mem_componentFinset {C : (incompGraph α).ConnectedComponent} {w : α} :
    w ∈ componentFinset C ↔ (incompGraph α).connectedComponentMk w = C := by
  unfold componentFinset
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

omit [Fintype α] in
/-- An element outside a component is comparable with each element of the component. -/
theorem lt_or_lt_of_ne_component {C : (incompGraph α).ConnectedComponent} {w c : α}
    (hw : (incompGraph α).connectedComponentMk w ≠ C)
    (hc : (incompGraph α).connectedComponentMk c = C) : w < c ∨ c < w := by
  have hne : w ≠ c := fun h => hw (h ▸ hc)
  have hni : ¬ Incomp w c := fun h =>
    hw ((ConnectedComponent.connectedComponentMk_eq_of_adj (G := incompGraph α) h).trans hc)
  by_cases h1 : w ≤ c
  · exact Or.inl (lt_of_le_of_ne h1 hne)
  · have h2 : c ≤ w := by
      by_contra h2
      exact hni ⟨h1, h2⟩
    exact Or.inr (lt_of_le_of_ne h2 hne.symm)

omit [Fintype α] in
/-- Along a walk inside a component, an element outside the component stays below, or stays
above. -/
theorem lt_iff_lt_of_walk {C : (incompGraph α).ConnectedComponent} {w : α}
    (hw : (incompGraph α).connectedComponentMk w ≠ C) {u v : α} (p : (incompGraph α).Walk u v) :
    (incompGraph α).connectedComponentMk u = C → (w < u ↔ w < v) := by
  induction p with
  | nil => exact fun _ => Iff.rfl
  | cons h p ih =>
    intro hu
    have hI : Incomp _ _ := h
    have hu' := (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hu
    refine Iff.trans ?_ (ih hu')
    constructor
    · intro hwu
      rcases lt_or_lt_of_ne_component hw hu' with h' | h'
      · exact h'
      · exact absurd (h'.trans hwu).le hI.2
    · intro hwu'
      rcases lt_or_lt_of_ne_component hw hu with h' | h'
      · exact h'
      · exact absurd (h'.trans hwu').le hI.1

/-- The vertex set of a connected component of `G(P)` is a block. -/
theorem isBlock_componentFinset (C : (incompGraph α).ConnectedComponent) :
    IsBlock (componentFinset C) := by
  intro w hw
  rw [mem_componentFinset] at hw
  have hlt : ∀ c c' : α, (incompGraph α).connectedComponentMk c = C →
      (incompGraph α).connectedComponentMk c' = C → (w < c ↔ w < c') := fun c c' hc hc' => by
    obtain ⟨p⟩ := ConnectedComponent.exact (hc.trans hc'.symm)
    exact lt_iff_lt_of_walk hw p hc
  by_cases hex : ∃ c, (incompGraph α).connectedComponentMk c = C ∧ w < c
  · obtain ⟨c₀, hc₀, hwc₀⟩ := hex
    left
    intro c hc
    exact (hlt c₀ c hc₀ (mem_componentFinset.1 hc)).1 hwc₀
  · right
    intro c hc
    rcases lt_or_lt_of_ne_component hw (mem_componentFinset.1 hc) with h | h
    · exact absurd ⟨c, mem_componentFinset.1 hc, h⟩ hex
    · exact h

/-- The incomparability graph of a connected component is connected. -/
theorem connected_componentFinset (C : (incompGraph α).ConnectedComponent) {x : α}
    (hx : x ∈ componentFinset C) : (incompGraph (componentFinset C)).Connected := by
  have key : ∀ {u v : α} (p : (incompGraph α).Walk u v) (hu : u ∈ componentFinset C)
      (hv : v ∈ componentFinset C),
      (incompGraph (componentFinset C)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v p
    induction p with
    | nil => exact fun _ _ => Reachable.refl _
    | cons h p ih =>
      intro hu hv
      have hu' := mem_componentFinset.2
        ((ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans
          (mem_componentFinset.1 hu))
      have hadj : (incompGraph (componentFinset C)).Adj ⟨_, hu⟩ ⟨_, hu'⟩ := h
      exact hadj.reachable.trans (ih hu' hv)
  have : Nonempty (componentFinset C) := ⟨⟨x, hx⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    ((mem_componentFinset.1 a.2).trans (mem_componentFinset.1 b.2).symm)
  exact key p a.2 b.2

/-- **Reduction to a connected incomparability graph** (ACPP v2, §4). -/
theorem acppParametric_of_connected (h : ACPPParametricConnected) : ACPPParametric := by
  intro D hD q m η hq hm hη0 hη1 hη2 hη3 α _ _ hnc hthin
  obtain ⟨x, y, hxy⟩ := hnc
  let C := (incompGraph α).connectedComponentMk x
  have hxK : x ∈ componentFinset C := mem_componentFinset.2 rfl
  have hyK : y ∈ componentFinset C := mem_componentFinset.2
    (ConnectedComponent.connectedComponentMk_eq_of_adj (G := incompGraph α) hxy).symm
  have hKne : (componentFinset C).Nonempty := ⟨x, hxK⟩
  have hncK : ∃ a b : componentFinset C, Incomp a b := ⟨⟨x, hxK⟩, ⟨y, hyK⟩, hxy⟩
  have hbal := h D hD q m η hq hm hη0 hη1 hη2 hη3 (componentFinset C)
    (connected_componentFinset C hxK) hncK (isThin_finsetCoe hthin _)
  exact hbal.trans_le (balance_le_of_isBlock (isBlock_componentFinset C) hKne ⟨x, y, hxy⟩)

end Component

end PosetSharedMiddle
