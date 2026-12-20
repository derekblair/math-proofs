import MathProofs.HasseStarForest.PartiteClique
import MathProofs.HasseStarForest.SerialFlowConservation
import MathProofs.HasseStarForest.Cut
import MathProofs.HasseStarForest.SignedFilter

/-!
# The injector network of a multicolored clique instance

This is §1 of the written reduction, as items of `MathProofs.HasseStarForest.Cut`.

A `Shape k G` names the `m` color pairs of a `k`-partite graph `G`, enumerates them by the
injectors `a : Fin m` through `ord`, fixes the carry range `[0, U]`, and assumes `2 ≤ k`.  An
`Item` is one arc of the network: the forced source item, a real edge chosen at an injector, a
carry out of an injector, a candidate of the left or right color leaving a pair node, or a
candidate of a color leaving its color node.  The nodes are numbered `0` (source), `1 + a`
(injector `a`), `1 + m + a` (pair node of `a`), `1 + 2m + i` (color node `i`); the sink is the
virtual cap.

A `Network` adds the radix constants `B`, `C`, the tag radix `H`, the payload radix `W` and the
inequalities of the record.  The size of an item is `W * tag + payload`.

The last sections identify, for every set `S` of items, the sum of any function over the items
of `S` that leave or enter a given node with sums over the item families (`sum_leave_inj`,
`sum_enter_pair`, …).  These identities turn conservation of size at a node into the tag and
payload equations of `SerialFlowConservation`.
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut

section Shape

variable {k : ℕ} {G : PartiteGraph k}

/-- The shape of the network: the number of color pairs, their enumeration by the injectors, the
carry range `[0, U]`, and the nondegeneracy of the color count. -/
structure Shape (k : ℕ) (G : PartiteGraph k) where
  /-- The number of color pairs, `k.choose 2`. -/
  m : ℕ
  /-- The color pair that each injector serves. -/
  ord : Fin m ≃ Pair k
  /-- The carries have payloads in `[0, U]`. -/
  U : ℕ
  hk : 2 ≤ k

theorem m_pos (sh : Shape k G) : 1 ≤ sh.m := by
  have h : 0 < Fintype.card (Pair k) :=
    Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  calc
    1 ≤ Fintype.card (Pair k) := h
    _ = Fintype.card (Fin sh.m) := (Fintype.card_congr sh.ord).symm
    _ = sh.m := Fintype.card_fin _

/-- The left color of the pair that injector `a` serves. -/
def leftC (sh : Shape k G) (a : Fin sh.m) : Fin k := (sh.ord a).1.1

/-- The right color of the pair that injector `a` serves. -/
def rightC (sh : Shape k G) (a : Fin sh.m) : Fin k := (sh.ord a).1.2

theorem leftC_lt_rightC (sh : Shape k G) (a : Fin sh.m) : leftC sh a < rightC sh a :=
  (sh.ord a).2

/-- The real edges that injector `a` may choose from: the edges of `G` between its two colors. -/
def Edge (sh : Shape k G) (a : Fin sh.m) :=
  {p : G.V (leftC sh a) × G.V (rightC sh a) // p ∈ G.edgeSet (leftC sh a) (rightC sh a)}

instance (sh : Shape k G) (a : Fin sh.m) : Fintype (Edge sh a) :=
  inferInstanceAs (Fintype {p : G.V (leftC sh a) × G.V (rightC sh a) //
    p ∈ G.edgeSet (leftC sh a) (rightC sh a)})

instance (sh : Shape k G) (a : Fin sh.m) : DecidableEq (Edge sh a) :=
  inferInstanceAs (DecidableEq {p : G.V (leftC sh a) × G.V (rightC sh a) //
    p ∈ G.edgeSet (leftC sh a) (rightC sh a)})

/-- One selectable item of the network. -/
inductive Item (k : ℕ) (G : PartiteGraph k) (sh : Shape k G) where
  /-- The forced item from the source to the first injector. -/
  | source : Item k G sh
  /-- A real edge chosen at injector `a`, on to the pair node of `a`. -/
  | edge (a : Fin sh.m) : Edge sh a → Item k G sh
  /-- The carry out of injector `a`: on to the next injector, or to the sink from the last one. -/
  | carry (a : Fin sh.m) : Fin (sh.U + 1) → Item k G sh
  /-- The candidate `x` of the left color, from the pair node of `a` to that color node. -/
  | left (a : Fin sh.m) : G.V (leftC sh a) → Item k G sh
  /-- The candidate `y` of the right color, from the pair node of `a` to that color node. -/
  | right (a : Fin sh.m) : G.V (rightC sh a) → Item k G sh
  /-- The candidate `x` of color `i`, from that color node to the sink. -/
  | sel (i : Fin k) : G.V i → Item k G sh

deriving instance DecidableEq, Fintype for Item

theorem edge_injective (sh : Shape k G) (a : Fin sh.m) : Function.Injective (Item.edge a) :=
  fun _ _ h => by injection h

theorem carry_injective (sh : Shape k G) (a : Fin sh.m) : Function.Injective (Item.carry a) :=
  fun _ _ h => by injection h

theorem left_injective (sh : Shape k G) (a : Fin sh.m) : Function.Injective (Item.left a) :=
  fun _ _ h => by injection h

theorem right_injective (sh : Shape k G) (a : Fin sh.m) : Function.Injective (Item.right a) :=
  fun _ _ h => by injection h

theorem sel_injective (sh : Shape k G) (i : Fin k) : Function.Injective (Item.sel i) :=
  fun _ _ h => by injection h

/-- The number of pairs in which `i` is the left color. -/
def dL (sh : Shape k G) (i : Fin k) : ℕ := Fintype.card {a : Fin sh.m // leftC sh a = i}

/-- The number of pairs in which `i` is the right color. -/
def dR (sh : Shape k G) (i : Fin k) : ℕ := Fintype.card {a : Fin sh.m // rightC sh a = i}

instance (sh : Shape k G) (i : Fin k) : Fintype {a : Fin sh.m // leftC sh a = i} :=
  Subtype.fintype fun _ => inferInstance

instance (sh : Shape k G) (i : Fin k) : Fintype {a : Fin sh.m // rightC sh a = i} :=
  Subtype.fintype fun _ => inferInstance

theorem lefts_card (sh : Shape k G) (i : Fin k) :
    #{a : Fin sh.m | leftC sh a = i} = #{p : Fin k × Fin k | p.1 < p.2 ∧ p.1 = i} := by
  classical
  rw [← Fintype.card_subtype]
  refine Finset.card_bij (fun a _ => ((sh.ord a : Pair k) : Fin k × Fin k)) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (sh.ord a).2, (Finset.mem_filter.1 ha).2⟩
  · intro a _ b _ h
    exact sh.ord.injective (Subtype.ext h)
  · intro p hp
    refine ⟨sh.ord.symm ⟨p, (Finset.mem_filter.1 hp).2.1⟩, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [sh.ord.apply_symm_apply]
      exact (Finset.mem_filter.1 hp).2.2
    · rw [sh.ord.apply_symm_apply]

theorem rights_card (sh : Shape k G) (i : Fin k) :
    #{a : Fin sh.m | rightC sh a = i} = #{p : Fin k × Fin k | p.1 < p.2 ∧ p.2 = i} := by
  classical
  rw [← Fintype.card_subtype]
  refine Finset.card_bij (fun a _ => ((sh.ord a : Pair k) : Fin k × Fin k)) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (sh.ord a).2, (Finset.mem_filter.1 ha).2⟩
  · intro a _ b _ h
    exact sh.ord.injective (Subtype.ext h)
  · intro p hp
    refine ⟨sh.ord.symm ⟨p, (Finset.mem_filter.1 hp).2.1⟩, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [sh.ord.apply_symm_apply]
      exact (Finset.mem_filter.1 hp).2.2
    · rw [sh.ord.apply_symm_apply]

theorem card_pairs_left (i : Fin k) :
    #{p : Fin k × Fin k | p.1 < p.2 ∧ p.1 = i} = #{j : Fin k | i < j} := by
  classical
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
  · intro p hp q hq h
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨hlt', rfl⟩ := (Finset.mem_filter.1 hq).2
    rfl
  · intro j hj
    refine ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2, rfl⟩, ?_⟩
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hj).2
    rfl

theorem card_pairs_right (i : Fin k) :
    #{p : Fin k × Fin k | p.1 < p.2 ∧ p.2 = i} = #{j : Fin k | j < i} := by
  classical
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
  · intro p hp q hq h
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨hlt', rfl⟩ := (Finset.mem_filter.1 hq).2
    rfl
  · intro j hj
    refine ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2, rfl⟩, ?_⟩
    obtain ⟨hlt, rfl⟩ := (Finset.mem_filter.1 hj).2
    rfl

theorem card_lt_add (i : Fin k) : #{j : Fin k | i < j} + #{j : Fin k | j < i} = k - 1 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (Finset.univ : Finset (Fin k))
    (fun j => i < j)
  have h2 : #{j : Fin k | ¬ i < j} = #{j : Fin k | (j : ℕ) < (i : ℕ) + 1} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
      rw [Fin.not_lt, Fin.le_def, Nat.lt_succ_iff])
  rw [h2, Fin.card_filter_val_lt] at h
  have hi := i.isLt
  simp only [min_eq_right (by omega)] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Every color lies in exactly `k - 1` pairs. -/
theorem dL_add_dR (sh : Shape k G) (i : Fin k) : dL sh i + dR sh i = k - 1 := by
  unfold dL dR
  rw [lefts_card, rights_card, card_pairs_left, card_pairs_right, card_lt_add]

theorem dL_le (sh : Shape k G) (i : Fin k) : dL sh i ≤ k := by
  have := dL_add_dR sh i
  omega

/-- The pairs in which `i` is the left color. -/
def lefts (sh : Shape k G) (i : Fin k) : Finset (Fin sh.m) :=
  Finset.univ.filter fun a => leftC sh a = i

/-- The pairs in which `i` is the right color. -/
def rights (sh : Shape k G) (i : Fin k) : Finset (Fin sh.m) :=
  Finset.univ.filter fun a => rightC sh a = i

theorem mem_lefts {sh : Shape k G} {i : Fin k} {a : Fin sh.m} : a ∈ lefts sh i ↔ leftC sh a = i := by
  simp [lefts]

theorem mem_rights {sh : Shape k G} {i : Fin k} {a : Fin sh.m} : a ∈ rights sh i ↔ rightC sh a = i := by
  simp [rights]

theorem card_lefts (sh : Shape k G) (i : Fin k) : (lefts sh i).card = dL sh i := by
  simp [lefts, dL, Fintype.card_subtype]

theorem card_rights (sh : Shape k G) (i : Fin k) : (rights sh i).card = dR sh i := by
  simp [rights, dR, Fintype.card_subtype]

/-- The code of a vertex, `A (x) = B · code x + (code x)²`. -/
def codeOf (G : PartiteGraph k) (B : ℕ) {i : Fin k} (x : G.V i) : ℕ :=
  B * G.code i x + (G.code i x) ^ 2

/-- The largest code: that of a vertex of code `N`. -/
abbrev Amax (G : PartiteGraph k) (B : ℕ) : ℕ := B * G.N + G.N ^ 2

theorem codeOf_pos (G : PartiteGraph k) (B : ℕ) {i : Fin k} (x : G.V i) : 0 < codeOf G B x := by
  unfold codeOf
  have := G.code_pos i x
  omega

theorem codeOf_le (G : PartiteGraph k) (B : ℕ) {i : Fin k} (x : G.V i) :
    codeOf G B x ≤ Amax G B := by
  unfold codeOf Amax
  have hle := G.code_le i x
  have h1 := Nat.mul_le_mul_left B hle
  have h2 := Nat.pow_le_pow_left hle 2
  omega

theorem codeOf_inj (G : PartiteGraph k) (B : ℕ) {i : Fin k} :
    Function.Injective (codeOf G B (i := i)) := by
  intro x y h
  exact G.code_inj i (SerialFlowConservation.endpoint_code_injective B h)

/-- The tag of an item: its size is `W * tag + payload`. -/
def tag (sh : Shape k G) (H : ℕ) : Item k G sh → ℕ
  | .source => H + 2 * sh.m
  | .edge _ _ => 2
  | .carry a _ => H + 2 * (sh.m - 1 - a.val)
  | .left _ _ | .right _ _ => 1
  | .sel _ _ => k - 1

/-- The payload of an item. -/
def payload (sh : Shape k G) (B C : ℕ) : Item k G sh → ℕ
  | .source => sh.U
  | .edge _ ⟨⟨x, y⟩, _⟩ => codeOf G B x + C * codeOf G B y
  | .carry _ q => q.val
  | .left _ x => codeOf G B x
  | .right _ y => C * codeOf G B y
  | .sel i x => (dL sh i + C * dR sh i) * codeOf G B x

@[simp] theorem tag_source (sh : Shape k G) (H : ℕ) :
    tag sh H .source = H + 2 * sh.m := rfl

@[simp] theorem tag_edge (sh : Shape k G) (H : ℕ) (a : Fin sh.m) (xy : Edge sh a) :
    tag sh H (.edge a xy) = 2 := rfl

@[simp] theorem tag_carry (sh : Shape k G) (H : ℕ) (a : Fin sh.m) (q : Fin (sh.U + 1)) :
    tag sh H (.carry a q) = H + 2 * (sh.m - 1 - a.val) := rfl

@[simp] theorem tag_left (sh : Shape k G) (H : ℕ) (a : Fin sh.m) (x : G.V (leftC sh a)) :
    tag sh H (.left a x) = 1 := rfl

@[simp] theorem tag_right (sh : Shape k G) (H : ℕ) (a : Fin sh.m) (y : G.V (rightC sh a)) :
    tag sh H (.right a y) = 1 := rfl

@[simp] theorem tag_sel (sh : Shape k G) (H : ℕ) (i : Fin k) (x : G.V i) :
    tag sh H (.sel i x) = k - 1 := rfl

@[simp] theorem payload_source (sh : Shape k G) (B C : ℕ) :
    payload sh B C .source = sh.U := rfl

@[simp] theorem payload_edge (sh : Shape k G) (B C : ℕ) (a : Fin sh.m) (x : G.V (leftC sh a))
    (y : G.V (rightC sh a)) (h : (x, y) ∈ G.edgeSet (leftC sh a) (rightC sh a)) :
    payload sh B C (.edge a ⟨(x, y), h⟩) = codeOf G B x + C * codeOf G B y := rfl

@[simp] theorem payload_carry (sh : Shape k G) (B C : ℕ) (a : Fin sh.m) (q : Fin (sh.U + 1)) :
    payload sh B C (.carry a q) = q.val := rfl

@[simp] theorem payload_left (sh : Shape k G) (B C : ℕ) (a : Fin sh.m) (x : G.V (leftC sh a)) :
    payload sh B C (.left a x) = codeOf G B x := rfl

@[simp] theorem payload_right (sh : Shape k G) (B C : ℕ) (a : Fin sh.m) (y : G.V (rightC sh a)) :
    payload sh B C (.right a y) = C * codeOf G B y := rfl

@[simp] theorem payload_sel (sh : Shape k G) (B C : ℕ) (i : Fin k) (x : G.V i) :
    payload sh B C (.sel i x) = (dL sh i + C * dR sh i) * codeOf G B x := rfl

/-- The anchor an item leaves. -/
def src (sh : Shape k G) : Item k G sh → Fin (1 + 2 * sh.m + k)
  | .source => ⟨0, by omega⟩
  | .edge a _ => ⟨1 + a.val, by have := a.isLt; omega⟩
  | .carry a _ => ⟨1 + a.val, by have := a.isLt; omega⟩
  | .left a _ => ⟨1 + sh.m + a.val, by have := a.isLt; omega⟩
  | .right a _ => ⟨1 + sh.m + a.val, by have := a.isLt; omega⟩
  | .sel i _ => ⟨1 + 2 * sh.m + i.val, by have := i.isLt; omega⟩

/-- The anchor an item enters; `none` is the sink. -/
def dst (sh : Shape k G) : Item k G sh → Option (Fin (1 + 2 * sh.m + k))
  | .source => some ⟨1, by have := sh.hk; omega⟩
  | .edge a _ => some ⟨1 + sh.m + a.val, by have := a.isLt; omega⟩
  | .carry a _ => if a.val + 1 < sh.m then some ⟨2 + a.val, by have := a.isLt; omega⟩ else none
  | .left a _ => some ⟨1 + 2 * sh.m + (leftC sh a).val, by have := (leftC sh a).isLt; omega⟩
  | .right a _ => some ⟨1 + 2 * sh.m + (rightC sh a).val, by have := (rightC sh a).isLt; omega⟩
  | .sel _ _ => none

@[simp] theorem src_val_source (sh : Shape k G) : (src sh .source).val = 0 := rfl

@[simp] theorem src_val_edge (sh : Shape k G) (a : Fin sh.m) (xy : Edge sh a) :
    (src sh (.edge a xy)).val = 1 + a.val := rfl

@[simp] theorem src_val_carry (sh : Shape k G) (a : Fin sh.m) (q : Fin (sh.U + 1)) :
    (src sh (.carry a q)).val = 1 + a.val := rfl

@[simp] theorem src_val_left (sh : Shape k G) (a : Fin sh.m) (x : G.V (leftC sh a)) :
    (src sh (.left a x)).val = 1 + sh.m + a.val := rfl

@[simp] theorem src_val_right (sh : Shape k G) (a : Fin sh.m) (y : G.V (rightC sh a)) :
    (src sh (.right a y)).val = 1 + sh.m + a.val := rfl

@[simp] theorem src_val_sel (sh : Shape k G) (i : Fin k) (x : G.V i) :
    (src sh (.sel i x)).val = 1 + 2 * sh.m + i.val := rfl

@[simp] theorem dstNode_val_source (sh : Shape k G) : (dstNode (dst sh) .source).val = 1 := rfl

@[simp] theorem dstNode_val_edge (sh : Shape k G) (a : Fin sh.m) (xy : Edge sh a) :
    (dstNode (dst sh) (.edge a xy)).val = 1 + sh.m + a.val := rfl

@[simp] theorem dstNode_val_carry (sh : Shape k G) (a : Fin sh.m) (q : Fin (sh.U + 1)) :
    (dstNode (dst sh) (.carry a q)).val =
      if a.val + 1 < sh.m then 2 + a.val else 1 + 2 * sh.m + k := by
  by_cases h : a.val + 1 < sh.m
  · simp [dstNode, dst, h]
  · simp [dstNode, dst, h]

@[simp] theorem dstNode_val_left (sh : Shape k G) (a : Fin sh.m) (x : G.V (leftC sh a)) :
    (dstNode (dst sh) (.left a x)).val = 1 + 2 * sh.m + (leftC sh a).val := rfl

@[simp] theorem dstNode_val_right (sh : Shape k G) (a : Fin sh.m) (y : G.V (rightC sh a)) :
    (dstNode (dst sh) (.right a y)).val = 1 + 2 * sh.m + (rightC sh a).val := rfl

@[simp] theorem dstNode_val_sel (sh : Shape k G) (i : Fin k) (x : G.V i) :
    (dstNode (dst sh) (.sel i x)).val = 1 + 2 * sh.m + k := rfl

/-- Every item points forward, towards the sink. -/
theorem forward (sh : Shape k G) : Forward (src sh) (dst sh) := by
  intro e
  cases e with
  | source => simp
  | edge a xy => have := a.isLt; simp; omega
  | carry a q =>
    have := a.isLt
    simp only [src_val_carry, dstNode_val_carry]
    split_ifs <;> omega
  | left a x => have := a.isLt; have := (leftC sh a).isLt; simp; omega
  | right a y => have := a.isLt; have := (rightC sh a).isLt; simp; omega
  | sel i x => have := i.isLt; simp; omega

end Shape

/-! ### The network and its constants -/

section Network

variable {k : ℕ} {G : PartiteGraph k}

/-- The injector network of a `k`-partite graph: its shape, the radix constants, and the
inequalities of the record that make conservation force the multicolored cliques. -/
structure Network (k : ℕ) (G : PartiteGraph k) extends Shape k G where
  /-- The radix of the vertex codes: `k` codes cannot carry out of the square digit. -/
  B : ℕ
  /-- The radix separating the two colors of a pair. -/
  C : ℕ
  /-- The tag radix: `H` exceeds `2m + 2` and twice the number of real edges plus two. -/
  H : ℕ
  /-- The payload radix: `W` exceeds the total payload of all items. -/
  W : ℕ
  hB : k * G.N ^ 2 < B
  hC : k * Amax G B < C
  hU : m * (1 + C) * Amax G B ≤ U
  hHm : 2 * m + 2 < H
  hHe : 2 * (∑ a : Fin m, Fintype.card (Edge (G := G) ⟨m, ord, U, hk⟩ a)) + 2 < H
  hW : ∑ e : Item k G ⟨m, ord, U, hk⟩, payload (G := G) ⟨m, ord, U, hk⟩ B C e < W

namespace Network

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

@[simp] theorem m_toShape : net.toShape.m = net.m := rfl

@[simp] theorem U_toShape : net.toShape.U = net.U := rfl

@[simp] theorem ord_toShape : net.toShape.ord = net.ord := rfl

end Network

end Network

/-! ### Sums over item families -/

section Sums

variable {α M : Type*} [DecidableEq α] [AddCommMonoid M]

/-- A finset covered by one family sums over the family. -/
theorem sum_eq_family {ι : Type*} (S : Finset α) (g : α → M) (c : ι → α)
    (hc : Function.Injective c) (hS : ∀ e ∈ S, ∃ i, c i = e) :
    ∑ e ∈ S, g e = ∑ i ∈ S.preimage c hc.injOn, g (c i) :=
  (Finset.sum_preimage c S hc.injOn g fun e he hr => absurd (hS e he) hr).symm

/-- A finset covered by two disjoint families sums over both. -/
theorem sum_eq_two_families {ι κ : Type*} (S : Finset α) (g : α → M) (c₁ : ι → α) (c₂ : κ → α)
    (h₁ : Function.Injective c₁) (h₂ : Function.Injective c₂) (hd : ∀ i j, c₁ i ≠ c₂ j)
    (hS : ∀ e ∈ S, (∃ i, c₁ i = e) ∨ (∃ j, c₂ j = e)) :
    ∑ e ∈ S, g e = (∑ i ∈ S.preimage c₁ h₁.injOn, g (c₁ i)) + ∑ j ∈ S.preimage c₂ h₂.injOn, g (c₂ j) := by
  classical
  have h₁' : ∑ e ∈ S.filter (fun e => e ∈ Set.range c₁), g e
      = ∑ i ∈ (S.filter (fun e => e ∈ Set.range c₁)).preimage c₁ h₁.injOn, g (c₁ i) :=
    (Finset.sum_preimage c₁ _ h₁.injOn g fun e he hr => absurd (Finset.mem_filter.1 he).2 hr).symm
  have h₂' : ∑ e ∈ S.filter (fun e => e ∉ Set.range c₁), g e
      = ∑ j ∈ (S.filter (fun e => e ∉ Set.range c₁)).preimage c₂ h₂.injOn, g (c₂ j) := by
    refine (Finset.sum_preimage c₂ _ h₂.injOn g ?_).symm
    intro e he hr
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hS e (Finset.mem_filter.1 he).1
    · exact absurd (Finset.mem_filter.1 he).2 (Set.mem_range_self i)
    · exact absurd hr (Set.mem_range_self j)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun e => e ∈ Set.range c₁) g, h₁', h₂']

/-- The family indexed by `Σ a, ι a` of families `c a` indexed by `a : Fin n`. -/
def sigmaFam {n : ℕ} {ι : Fin n → Type} {α : Type*} (c : (a : Fin n) → ι a → α) :
    (Σ a : Fin n, ι a) → α := fun p => c p.1 p.2

theorem sigmaFam_injective {n : ℕ} {ι : Fin n → Type} {α : Type*} (c : (a : Fin n) → ι a → α)
    (hc : ∀ a, Function.Injective (c a)) (hdisj : ∀ a a' i i', a ≠ a' → c a i ≠ c a' i') :
    Function.Injective (sigmaFam c) := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ h
  have haa : a = a' := by
    by_contra hne
    exact hdisj a a' i i' hne h
  cases haa
  exact Sigma.ext rfl (hc a h)

theorem sum_preimage_fin {n : ℕ} {ι : Fin n → Type} [Fintype ι] (S : Finset α) (g : α → M)
    (c : (a : Fin n) → ι a → α) (hc : ∀ a, Function.Injective (c a))
    (hdisj : ∀ a a' i i', a ≠ a' → c a i ≠ c a' i') :
    ∑ p ∈ S.preimage (sigmaFam c) (sigmaFam_injective c hc hdisj), g (sigmaFam c p)
      = ∑ a : Fin n, ∑ i ∈ S.preimage (c a) (hc a).injOn, g (c a i) := by
  have hset : S.preimage (sigmaFam c) (sigmaFam_injective c hc hdisj)
      = Finset.univ.sigma (fun a => S.preimage (c a) (hc a).injOn) := by
    ext ⟨a, i⟩
    simp [sigmaFam, Finset.mem_preimage, Finset.mem_sigma]
  rw [hset, Finset.sum_sigma]
  rfl

/-- A finset covered by two families indexed by `Fin n` sums over the families. -/
theorem sum_eq_two_families_fin {n : ℕ} {ι₁ ι₂ : Fin n → Type} [Fintype ι₁] [Fintype ι₂]
    (S : Finset α) (g : α → M) (c₁ : (a : Fin n) → ι₁ a → α) (c₂ : (a : Fin n) → ι₂ a → α)
    (h₁ : ∀ a, Function.Injective (c₁ a)) (h₂ : ∀ a, Function.Injective (c₂ a))
    (hd : ∀ a a' i j, c₁ a i ≠ c₂ a' j)
    (hd₁ : ∀ a a' i i', a ≠ a' → c₁ a i ≠ c₁ a' i')
    (hd₂ : ∀ a a' j j', a ≠ a' → c₂ a j ≠ c₂ a' j')
    (hS : ∀ e ∈ S, (∃ a i, c₁ a i = e) ∨ (∃ a j, c₂ a j = e)) :
    ∑ e ∈ S, g e = (∑ a : Fin n, ∑ i ∈ S.preimage (c₁ a) (h₁ a).injOn, g (c₁ a i))
      + ∑ a : Fin n, ∑ j ∈ S.preimage (c₂ a) (h₂ a).injOn, g (c₂ a j) := by
  classical
  rw [sum_eq_two_families S g (sigmaFam c₁) (sigmaFam c₂) (sigmaFam_injective c₁ h₁ hd₁)
    (sigmaFam_injective c₂ h₂ hd₂) (fun p q h => ?_)
    (fun e he => by
      obtain ⟨a, i, rfl⟩ | ⟨a, j, rfl⟩ := hS e he
      · exact Or.inl ⟨⟨a, i⟩, rfl⟩
      · exact Or.inr ⟨⟨a, j⟩, rfl⟩)]
  · obtain ⟨a, i⟩ := p
    obtain ⟨a', j⟩ := q
    exact hd a a' i j h
  · rw [sum_preimage_fin S g c₁ h₁ hd₁, sum_preimage_fin S g c₂ h₂ hd₂]

/-- A finset all of whose elements equal `a`. -/
theorem sum_subset_singleton (S : Finset α) (a : α) (h : ∀ e ∈ S, e = a) (g : α → M) :
    ∑ e ∈ S, g e = if a ∈ S then g a else 0 := by
  by_cases hm : a ∈ S
  · rw [if_pos hm]
    have hS : S = {a} := by
      ext e
      constructor
      · intro he; simpa using h e he
      · intro he; rw [Finset.mem_singleton.mp he]; exact hm
    rw [hS]
    simp
  · rw [if_neg hm]
    have hS : S = ∅ := by
      ext e
      simp only [Finset.mem_empty, false_iff, not_not]
      intro he
      rw [h e he] at he
      exact hm he
    rw [hS]
    simp

end Sums

section Flows

variable {k : ℕ} {G : PartiteGraph k} {sh : Shape k G} {M : Type*} [AddCommMonoid M]

/-- The selected edges at injector `a`. -/
def edgeSel (S : Finset (Item k G sh)) (a : Fin sh.m) : Finset (Edge sh a) :=
  S.preimage (Item.edge a) (edge_injective sh a)

/-- The selected carries out of injector `a`. -/
def carries (S : Finset (Item k G sh)) (a : Fin sh.m) : Finset (Fin (sh.U + 1)) :=
  S.preimage (Item.carry a) (carry_injective sh a)

/-- The selected candidates of the left color of the pair of `a`. -/
def leftSel (S : Finset (Item k G sh)) (a : Fin sh.m) : Finset (G.V (leftC sh a)) :=
  S.preimage (Item.left a) (left_injective sh a)

/-- The selected candidates of the right color of the pair of `a`. -/
def rightSel (S : Finset (Item k G sh)) (a : Fin sh.m) : Finset (G.V (rightC sh a)) :=
  S.preimage (Item.right a) (right_injective sh a)

/-- The selected candidates of color `i`. -/
def selSel (S : Finset (Item k G sh)) (i : Fin k) : Finset (G.V i) :=
  S.preimage (Item.sel i) (sel_injective sh i)

theorem mem_edgeSel {S : Finset (Item k G sh)} {a : Fin sh.m} {xy : Edge sh a} :
    xy ∈ edgeSel S a ↔ Item.edge a xy ∈ S := Finset.mem_preimage

theorem mem_carries {S : Finset (Item k G sh)} {a : Fin sh.m} {q : Fin (sh.U + 1)} :
    q ∈ carries S a ↔ Item.carry a q ∈ S := Finset.mem_preimage

theorem mem_leftSel {S : Finset (Item k G sh)} {a : Fin sh.m} {x : G.V (leftC sh a)} :
    x ∈ leftSel S a ↔ Item.left a x ∈ S := Finset.mem_preimage

theorem mem_rightSel {S : Finset (Item k G sh)} {a : Fin sh.m} {y : G.V (rightC sh a)} :
    y ∈ rightSel S a ↔ Item.right a y ∈ S := Finset.mem_preimage

theorem mem_selSel {S : Finset (Item k G sh)} {i : Fin k} {x : G.V i} :
    x ∈ selSel S i ↔ Item.sel i x ∈ S := Finset.mem_preimage

/-- The items of `S` leaving node `t`. -/
def leave (S : Finset (Item k G sh)) (t : ℕ) : Finset (Item k G sh) :=
  S.filter fun e => (src sh e).val = t

/-- The items of `S` entering node `t`. -/
def enter (S : Finset (Item k G sh)) (t : ℕ) : Finset (Item k G sh) :=
  S.filter fun e => (dstNode (dst sh) e).val = t

theorem mem_leave {S : Finset (Item k G sh)} {t : ℕ} {e : Item k G sh} :
    e ∈ leave S t ↔ e ∈ S ∧ (src sh e).val = t := Finset.mem_filter ..

theorem mem_enter {S : Finset (Item k G sh)} {t : ℕ} {e : Item k G sh} :
    e ∈ enter S t ↔ e ∈ S ∧ (dstNode (dst sh) e).val = t := Finset.mem_filter ..

/-! **Which items can leave or enter a given node.** -/

theorem leave_zero_cover {S : Finset (Item k G sh)} {e : Item k G sh} (he : e ∈ leave S 0) :
    e = Item.source := by
  have h := (mem_leave.1 he).2
  cases e with
  | source => rfl
  | edge a xy => have := a.isLt; simp only [src_val_edge] at h; omega
  | carry a q => have := a.isLt; simp only [src_val_carry] at h; omega
  | left a x => have := a.isLt; simp only [src_val_left] at h; omega
  | right a y => have := a.isLt; simp only [src_val_right] at h; omega
  | sel i x => have := i.isLt; simp only [src_val_sel] at h; omega

theorem enter_one_cover {S : Finset (Item k G sh)} {e : Item k G sh} (he : e ∈ enter S 1) :
    e = Item.source := by
  have h := (mem_enter.1 he).2
  have hm := m_pos sh
  have hk := sh.hk
  cases e with
  | source => rfl
  | edge a xy => have := a.isLt; simp only [dstNode_val_edge] at h; omega
  | carry a q =>
    have := a.isLt
    simp only [dstNode_val_carry] at h
    split_ifs at h <;> omega
  | left a x => simp only [dstNode_val_left] at h; omega
  | right a y => simp only [dstNode_val_right] at h; omega
  | sel i x => simp only [dstNode_val_sel] at h; omega

theorem leave_inj_cover {S : Finset (Item k G sh)} {a : Fin sh.m} {e : Item k G sh}
    (he : e ∈ leave S (1 + a.val)) :
    (∃ xy : Edge sh a, Item.edge a xy = e) ∨ (∃ q : Fin (sh.U + 1), Item.carry a q = e) := by
  have h := (mem_leave.1 he).2
  cases e with
  | source => simp at h
  | edge a' xy =>
    have := a'.isLt
    simp only [src_val_edge] at h
    have haa : a' = a := Fin.ext (by omega)
    subst haa
    exact Or.inl ⟨xy, rfl⟩
  | carry a' q =>
    have := a'.isLt
    simp only [src_val_carry] at h
    have haa : a' = a := Fin.ext (by omega)
    subst haa
    exact Or.inr ⟨q, rfl⟩
  | left a' x => have := a'.isLt; have := a.isLt; simp only [src_val_left] at h; omega
  | right a' x => have := a'.isLt; have := a.isLt; simp only [src_val_right] at h; omega
  | sel i x => have := i.isLt; simp only [src_val_sel] at h; omega

theorem enter_succ_cover {S : Finset (Item k G sh)} {a : Fin sh.m} (ha : a.val + 1 < sh.m)
    {e : Item k G sh} (he : e ∈ enter S (2 + a.val)) :
    ∃ q : Fin (sh.U + 1), Item.carry a q = e := by
  have h := (mem_enter.1 he).2
  have hm := m_pos sh
  cases e with
  | source => simp only [dstNode_val_source] at h; omega
  | edge a' xy => have := a'.isLt; simp only [dstNode_val_edge] at h; omega
  | carry a' q =>
    have := a'.isLt
    simp only [dstNode_val_carry] at h
    split_ifs at h
    · have haa : a' = a := Fin.ext (by omega)
      subst haa
      exact ⟨q, rfl⟩
    · omega
  | left a' x => simp only [dstNode_val_left] at h; omega
  | right a' x => simp only [dstNode_val_right] at h; omega
  | sel i x => simp only [dstNode_val_sel] at h; omega

theorem leave_pair_cover {S : Finset (Item k G sh)} {a : Fin sh.m} {e : Item k G sh}
    (he : e ∈ leave S (1 + sh.m + a.val)) :
    (∃ x : G.V (leftC sh a), Item.left a x = e) ∨ (∃ y : G.V (rightC sh a), Item.right a y = e) := by
  have h := (mem_leave.1 he).2
  cases e with
  | source => simp at h
  | edge a' xy => have := a'.isLt; simp only [src_val_edge] at h; omega
  | carry a' q => have := a'.isLt; simp only [src_val_carry] at h; omega
  | left a' x =>
    have := a.isLt
    simp only [src_val_left] at h
    have haa : a' = a := Fin.ext (by omega)
    subst haa
    exact Or.inl ⟨x, rfl⟩
  | right a' y =>
    have := a.isLt
    simp only [src_val_right] at h
    have haa : a' = a := Fin.ext (by omega)
    subst haa
    exact Or.inr ⟨y, rfl⟩
  | sel i x => have := a.isLt; have := i.isLt; simp only [src_val_sel] at h; omega

theorem enter_pair_cover {S : Finset (Item k G sh)} {a : Fin sh.m} {e : Item k G sh}
    (he : e ∈ enter S (1 + sh.m + a.val)) :
    ∃ xy : Edge sh a, Item.edge a xy = e := by
  have h := (mem_enter.1 he).2
  have hm := m_pos sh
  cases e with
  | source => simp only [dstNode_val_source] at h; omega
  | edge a' xy =>
    have := a.isLt
    simp only [dstNode_val_edge] at h
    have haa : a' = a := Fin.ext (by omega)
    subst haa
    exact ⟨xy, rfl⟩
  | carry a' q =>
    have := a'.isLt
    simp only [dstNode_val_carry] at h
    split_ifs at h <;> omega
  | left a' x => simp only [dstNode_val_left] at h; omega
  | right a' y => simp only [dstNode_val_right] at h; omega
  | sel i x => simp only [dstNode_val_sel] at h; omega

theorem leave_col_cover {S : Finset (Item k G sh)} {i : Fin k} {e : Item k G sh}
    (he : e ∈ leave S (1 + 2 * sh.m + i.val)) :
    ∃ x : G.V i, Item.sel i x = e := by
  have h := (mem_leave.1 he).2
  have hi := i.isLt
  cases e with
  | source => simp at h
  | edge a xy => have := a.isLt; simp only [src_val_edge] at h; omega
  | carry a q => have := a.isLt; simp only [src_val_carry] at h; omega
  | left a x => have := a.isLt; simp only [src_val_left] at h; omega
  | right a y => have := a.isLt; simp only [src_val_right] at h; omega
  | sel i' x =>
    simp only [src_val_sel] at h
    have hii : i' = i := Fin.ext (by omega)
    subst hii
    exact ⟨x, rfl⟩

theorem enter_col_cover {S : Finset (Item k G sh)} {i : Fin k} {e : Item k G sh}
    (he : e ∈ enter S (1 + 2 * sh.m + i.val)) :
    (∃ a : Fin sh.m, ∃ x : G.V (leftC sh a), Item.left a x = e) ∨
      (∃ a : Fin sh.m, ∃ y : G.V (rightC sh a), Item.right a y = e) := by
  have h := (mem_enter.1 he).2
  have hm := m_pos sh
  have hi := i.isLt
  cases e with
  | source => simp only [dstNode_val_source] at h; omega
  | edge a xy => have := a.isLt; simp only [dstNode_val_edge] at h; omega
  | carry a q =>
    have := a.isLt
    simp only [dstNode_val_carry] at h
    split_ifs at h <;> omega
  | left a x => exact Or.inl ⟨a, x, rfl⟩
  | right a y => exact Or.inr ⟨a, y, rfl⟩
  | sel i' x => simp only [dstNode_val_sel] at h; omega

/-! **The preimages of the item families under the node filters.** -/

theorem preimage_leave_edge (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (leave S (1 + a.val)).preimage (Item.edge a) (edge_injective sh a) = edgeSel S a := by
  ext xy
  simp [edgeSel, Finset.mem_preimage, leave]

theorem preimage_leave_carry (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (leave S (1 + a.val)).preimage (Item.carry a) (carry_injective sh a) = carries S a := by
  ext q
  simp [carries, Finset.mem_preimage, leave]

theorem preimage_enter_carry (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (enter S (2 + a.val)).preimage (Item.carry a) (carry_injective sh a) = carries S a := by
  ext q
  simp [carries, Finset.mem_preimage, enter]

theorem preimage_leave_left (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (leave S (1 + sh.m + a.val)).preimage (Item.left a) (left_injective sh a) = leftSel S a := by
  ext x
  simp [leftSel, Finset.mem_preimage, leave]

theorem preimage_leave_right (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (leave S (1 + sh.m + a.val)).preimage (Item.right a) (right_injective sh a) = rightSel S a := by
  ext y
  simp [rightSel, Finset.mem_preimage, leave]

theorem preimage_enter_edge (S : Finset (Item k G sh)) (a : Fin sh.m) :
    (enter S (1 + sh.m + a.val)).preimage (Item.edge a) (edge_injective sh a) = edgeSel S a := by
  ext xy
  simp [edgeSel, Finset.mem_preimage, enter]

theorem preimage_leave_sel (S : Finset (Item k G sh)) (i : Fin k) :
    (leave S (1 + 2 * sh.m + i.val)).preimage (Item.sel i) (sel_injective sh i) = selSel S i := by
  ext x
  simp [selSel, Finset.mem_preimage, leave]

theorem preimage_enter_left (S : Finset (Item k G sh)) (i : Fin k) (a : Fin sh.m) :
    (enter S (1 + 2 * sh.m + i.val)).preimage (Item.left a) (left_injective sh a)
      = if leftC sh a = i then leftSel S a else ∅ := by
  by_cases h : leftC sh a = i
  · rw [if_pos h]
    ext x
    simp [leftSel, Finset.mem_preimage, enter, h, Fin.val_eq_val]
  · rw [if_neg h]
    ext x
    simp [leftSel, Finset.mem_preimage, enter, h, Fin.val_eq_val]

theorem preimage_enter_right (S : Finset (Item k G sh)) (i : Fin k) (a : Fin sh.m) :
    (enter S (1 + 2 * sh.m + i.val)).preimage (Item.right a) (right_injective sh a)
      = if rightC sh a = i then rightSel S a else ∅ := by
  by_cases h : rightC sh a = i
  · rw [if_pos h]
    ext y
    simp [rightSel, Finset.mem_preimage, enter, h, Fin.val_eq_val]
  · rw [if_neg h]
    ext y
    simp [rightSel, Finset.mem_preimage, enter, h, Fin.val_eq_val]

/-! **The flow through each node, by item family.** -/

variable (S : Finset (Item k G sh)) (g : Item k G sh → M)

theorem sum_leave_zero : ∑ e ∈ leave S 0, g e = if Item.source ∈ S then g Item.source else 0 := by
  rw [sum_subset_singleton _ _ (leave_zero_cover (S := S) (sh := sh)) g]
  simp [leave]

theorem sum_enter_one : ∑ e ∈ enter S 1, g e = if Item.source ∈ S then g Item.source else 0 := by
  rw [sum_subset_singleton _ _ (enter_one_cover (S := S) (sh := sh)) g]
  simp [enter]

theorem sum_leave_inj (a : Fin sh.m) :
    ∑ e ∈ leave S (1 + a.val), g e =
      (∑ xy ∈ edgeSel S a, g (Item.edge a xy)) + ∑ q ∈ carries S a, g (Item.carry a q) := by
  rw [sum_eq_two_families _ g (Item.edge a) (Item.carry a) (edge_injective sh a)
    (carry_injective sh a) (fun _ _ h => nomatch h) (leave_inj_cover (S := S) (sh := sh)),
    preimage_leave_edge S a, preimage_leave_carry S a]

theorem sum_enter_succ (a : Fin sh.m) (ha : a.val + 1 < sh.m) :
    ∑ e ∈ enter S (2 + a.val), g e = ∑ q ∈ carries S a, g (Item.carry a q) := by
  rw [sum_eq_family _ g (Item.carry a) (carry_injective sh a) (enter_succ_cover (S := S) ha),
    preimage_enter_carry S a]

theorem sum_leave_pair (a : Fin sh.m) :
    ∑ e ∈ leave S (1 + sh.m + a.val), g e =
      (∑ x ∈ leftSel S a, g (Item.left a x)) + ∑ y ∈ rightSel S a, g (Item.right a y) := by
  rw [sum_eq_two_families _ g (Item.left a) (Item.right a) (left_injective sh a)
    (right_injective sh a) (fun _ _ h => nomatch h) (leave_pair_cover (S := S) (sh := sh)),
    preimage_leave_left S a, preimage_leave_right S a]

theorem sum_enter_pair (a : Fin sh.m) :
    ∑ e ∈ enter S (1 + sh.m + a.val), g e = ∑ xy ∈ edgeSel S a, g (Item.edge a xy) := by
  rw [sum_eq_family _ g (Item.edge a) (edge_injective sh a) (enter_pair_cover (S := S) (sh := sh)),
    preimage_enter_edge S a]

theorem sum_leave_col (i : Fin k) :
    ∑ e ∈ leave S (1 + 2 * sh.m + i.val), g e = ∑ x ∈ selSel S i, g (Item.sel i x) := by
  rw [sum_eq_family _ g (Item.sel i) (sel_injective sh i) (leave_col_cover (S := S) (sh := sh)),
    preimage_leave_sel S i]

theorem sum_enter_col (i : Fin k) :
    ∑ e ∈ enter S (1 + 2 * sh.m + i.val), g e =
      (∑ a ∈ lefts sh i, ∑ x ∈ leftSel S a, g (Item.left a x)) +
        ∑ a ∈ rights sh i, ∑ y ∈ rightSel S a, g (Item.right a y) := by
  classical
  rw [sum_eq_two_families_fin _ g (fun (a : Fin sh.m) (x : G.V (leftC sh a)) => Item.left a x)
    (fun (a : Fin sh.m) (y : G.V (rightC sh a)) => Item.right a y)
    (fun a => left_injective sh a) (fun a => right_injective sh a)
    (fun _ _ _ _ h => nomatch h)
    (fun a a' _ _ hne h => by
      injection h with h1 _
      exact hne h1)
    (fun a a' _ _ hne h => by
      injection h with h1 _
      exact hne h1)
    (enter_col_cover (S := S) (sh := sh))]
  rw [Finset.sum_congr rfl (fun a _ => preimage_enter_left S i a),
    Finset.sum_congr rfl (fun a _ => preimage_enter_right S i a)]
  simp only [Finset.sum_ite, Finset.sum_empty]
  unfold lefts rights
  rw [← Finset.sum_filter (Finset.univ : Finset (Fin sh.m))
      (fun a => leftC sh a = i) (fun a => ∑ x ∈ leftSel S a, g (Item.left a x)),
    ← Finset.sum_filter (Finset.univ : Finset (Fin sh.m))
      (fun a => rightC sh a = i) (fun a => ∑ y ∈ rightSel S a, g (Item.right a y))]

/-- The cut flow of `Cut` is the sum over the items of `S` leaving the node. -/
theorem outflow_eq (w : Item k G sh → ℕ) (t : ℕ) :
    Cut.outflow (src sh) w S t = ((∑ e ∈ leave S t, w e : ℕ) : ℤ) := by
  simp only [Cut.outflow, leave, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast
  split_ifs <;> rfl

/-- The inflow of `Cut` is the sum over the items of `S` entering the node. -/
theorem inflow_eq (w : Item k G sh → ℕ) (t : ℕ) :
    Cut.inflow (dst sh) w S t = ((∑ e ∈ enter S t, w e : ℕ) : ℤ) := by
  simp only [Cut.inflow, enter, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast
  split_ifs <;> rfl

end Flows

end HasseStarForest.CliqueNetwork
