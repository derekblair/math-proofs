import MathProofs.HasseStarForest.CliqueNetwork
import MathProofs.HasseStarForest.PartiteCard

/-!
# The item families: sums over the items, their number, and their bounds

The items of a network are the source item, the edges chosen at the injectors, the carries out
of the injectors, the candidates leaving the pair nodes and the candidates leaving the color
nodes.  Summing a function over the items sums it over these six families (`sum_item`), so
the number of items is the sum of the sizes of the families (`card_item`).

From the cardinalities of the graph — at most `N` vertices per color class
(`PartiteClique.card_V_le`), hence at most `N ^ 2` edges between two classes and at most
`k ^ 2` color pairs — follow the bounds of §4 of the record: the number of items is at most
`1 + k ^ 2 N ^ 2 + k ^ 2 (U + 1) + 2 k ^ 2 N + k N` (`card_le`); every payload is at most
`U + k (1 + C) Amax` (`payload_le`), so the total payload is at most the number of items times
that (`sum_payload_le`); every tag is at most `H + 2m + k` (`tag_le`), so every size is at most
`W (H + 2m + k) + U + k (1 + C) Amax` (`d_le`) and the total size at most the number of
items times that (`sum_d_le`).
-/

namespace HasseStarForest.CliqueNetwork

open scoped BigOperators
open PartiteClique HasseStarForest.Cut

section Sums

variable {k : ℕ} {G : PartiteGraph k} (sh : Shape k G)

/-- The item families other than the source item, as one index type. -/
abbrev Rest (k : ℕ) (G : PartiteGraph k) (sh : Shape k G) :=
  (Σ a : Fin sh.m, Edge sh a) ⊕
    ((Σ _a : Fin sh.m, Fin (sh.U + 1)) ⊕
      ((Σ a : Fin sh.m, G.V (leftC sh a)) ⊕
        ((Σ a : Fin sh.m, G.V (rightC sh a)) ⊕ (Σ i : Fin k, G.V i))))

/-- The items of the families other than the source item. -/
def restItem : Rest k G sh → Item k G sh
  | .inl ⟨a, xy⟩ => .edge a xy
  | .inr (.inl ⟨a, q⟩) => .carry a q
  | .inr (.inr (.inl ⟨a, x⟩)) => .left a x
  | .inr (.inr (.inr (.inl ⟨a, y⟩))) => .right a y
  | .inr (.inr (.inr (.inr ⟨i, x⟩))) => .sel i x

theorem restItem_injective : Function.Injective (restItem (k := k) (G := G) (sh := sh)) := by
  rintro (⟨a, xy⟩ | ⟨a, q⟩ | ⟨a, x⟩ | ⟨a, y⟩ | ⟨i, x⟩)
    (⟨b, zw⟩ | ⟨b, r⟩ | ⟨b, y'⟩ | ⟨b, z⟩ | ⟨j, y'⟩) h <;>
    simp_all [restItem]

/-- **Summing over the items is summing over each family.** -/
theorem sum_item {M : Type*} [AddCommMonoid M] (g : Item k G sh → M) :
    ∑ e, g e = g Item.source
      + ((∑ a, ∑ xy : Edge sh a, g (Item.edge a xy))
      + ((∑ a, ∑ q : Fin (sh.U + 1), g (Item.carry a q))
      + ((∑ a, ∑ x : G.V (leftC sh a), g (Item.left a x))
      + ((∑ a, ∑ y : G.V (rightC sh a), g (Item.right a y))
      + (∑ i, ∑ x : G.V i, g (Item.sel i x)))))) := by
  classical
  rw [sum_eq_two_families (Finset.univ : Finset (Item k G sh)) g (fun _ : PUnit => Item.source)
    (restItem (k := k) (G := G) (sh := sh)) (fun _ _ _ => PUnit.ext _ _) (restItem_injective sh)
    (by
      rintro _ (⟨a, xy⟩ | ⟨a, q⟩ | ⟨a, x⟩ | ⟨a, y⟩ | ⟨i, x⟩) <;> simp [restItem])
    (by
      rintro (_ | ⟨a, xy⟩ | ⟨a, q⟩ | ⟨a, x⟩ | ⟨a, y⟩ | ⟨i, x⟩) _
      · exact Or.inl ⟨PUnit.unit, rfl⟩
      · exact Or.inr ⟨.inl ⟨a, xy⟩, rfl⟩
      · exact Or.inr ⟨.inr (.inl ⟨a, q⟩), rfl⟩
      · exact Or.inr ⟨.inr (.inr (.inl ⟨a, x⟩)), rfl⟩
      · exact Or.inr ⟨.inr (.inr (.inr (.inl ⟨a, y⟩))), rfl⟩
      · exact Or.inr ⟨.inr (.inr (.inr (.inr ⟨i, x⟩))), rfl⟩)]
  simp only [Finset.preimage_univ, Fintype.sum_sum_type, Fintype.sum_sigma, restItem,
    Finset.univ_punit, Finset.sum_singleton]

/-- The number of items is one plus the sizes of the other families. -/
theorem card_item :
    Fintype.card (Item k G sh) = 1 + (∑ a, Fintype.card (Edge sh a))
      + ((∑ _a : Fin sh.m, (sh.U + 1))
      + ((∑ a, Fintype.card (G.V (leftC sh a)))
      + ((∑ a, Fintype.card (G.V (rightC sh a)))
      + ∑ i, Fintype.card (G.V i)))) := by
  classical
  show (Finset.univ : Finset (Item k G sh)).card = _
  rw [Finset.card_eq_sum_ones (Finset.univ : Finset (Item k G sh)), sum_item]
  simp
  omega

end Sums

/-! ### Cardinalities -/

section Bounds

variable {k : ℕ} {G : PartiteGraph k} (sh : Shape k G)

/-- There are at most `k ^ 2` color pairs. -/
theorem m_le_sq (h : sh.m = Fintype.card (Pair k)) : sh.m ≤ k ^ 2 := by
  rw [h, card_pair k, Nat.choose_two_right]
  calc
    k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ _
    _ ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    _ = k ^ 2 := by ring

/-- An injector's edges are pairs of vertices, at most `N ^ 2`. -/
theorem card_Edge_le (a : Fin sh.m) : Fintype.card (Edge sh a) ≤ G.N ^ 2 := by
  refine le_trans (Fintype.card_subtype_le _) ?_
  rw [Fintype.card_prod]
  calc
    Fintype.card (G.V (leftC sh a)) * Fintype.card (G.V (rightC sh a)) ≤ G.N * G.N :=
      Nat.mul_le_mul (card_V_le G _) (card_V_le G _)
    _ = G.N ^ 2 := by ring

/-- The edges of all injectors: at most `k ^ 2 N ^ 2`. -/
theorem sum_card_Edge_le (hm : sh.m ≤ k ^ 2) :
    (∑ a : Fin sh.m, Fintype.card (Edge sh a)) ≤ k ^ 2 * G.N ^ 2 := by
  calc
    (∑ a : Fin sh.m, Fintype.card (Edge sh a)) ≤ ∑ _a : Fin sh.m, G.N ^ 2 :=
      Finset.sum_le_sum fun a _ => card_Edge_le sh a
    _ = sh.m * G.N ^ 2 := by simp
    _ ≤ k ^ 2 * G.N ^ 2 := Nat.mul_le_mul_right _ hm

/-- The candidates leaving the pair nodes on the left: at most `m N`. -/
theorem sum_card_left_le :
    (∑ a : Fin sh.m, Fintype.card (G.V (leftC sh a))) ≤ sh.m * G.N := by
  calc
    (∑ a : Fin sh.m, Fintype.card (G.V (leftC sh a))) ≤ ∑ _a : Fin sh.m, G.N :=
      Finset.sum_le_sum fun a _ => card_V_le G _
    _ = sh.m * G.N := by simp

/-- The candidates leaving the pair nodes on the right: at most `m N`. -/
theorem sum_card_right_le :
    (∑ a : Fin sh.m, Fintype.card (G.V (rightC sh a))) ≤ sh.m * G.N := by
  calc
    (∑ a : Fin sh.m, Fintype.card (G.V (rightC sh a))) ≤ ∑ _a : Fin sh.m, G.N :=
      Finset.sum_le_sum fun a _ => card_V_le G _
    _ = sh.m * G.N := by simp

/-- The candidates leaving the color nodes: at most `k N`. -/
theorem sum_card_sel_le : (∑ i : Fin k, Fintype.card (G.V i)) ≤ k * G.N := by
  calc
    (∑ i : Fin k, Fintype.card (G.V i)) ≤ ∑ _i : Fin k, G.N :=
      Finset.sum_le_sum fun i _ => card_V_le G _
    _ = k * G.N := by simp

/-- **A bound on the number of items**: the source item, at most `k ^ 2 N ^ 2` edges,
`k ^ 2 (U + 1)` carries, at most `2 k ^ 2 N` endpoints and at most `k N` selectors. -/
theorem card_le (hk : 2 ≤ k) (hm : sh.m ≤ k ^ 2) :
    Fintype.card (Item k G sh) ≤
      1 + k ^ 2 * G.N ^ 2 + k ^ 2 * (sh.U + 1) + 2 * k ^ 2 * G.N + k * G.N := by
  classical
  rw [card_item]
  have h1 := sum_card_Edge_le sh hm
  have h2 := sum_card_left_le (G := G) sh
  have h3 := sum_card_right_le (G := G) sh
  have h4 := sum_card_sel_le (G := G) (k := k)
  have h5 : (∑ _a : Fin sh.m, (sh.U + 1)) = sh.m * (sh.U + 1) := by
    simp
  have hk' : k ≤ k ^ 2 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 2 by omega)
    simpa using this
  have h6 : k * G.N ≤ k ^ 2 * G.N := Nat.mul_le_mul_right G.N hk'
  have h7 : sh.m * (sh.U + 1) ≤ k ^ 2 * (sh.U + 1) := Nat.mul_le_mul_right _ hm
  have h8 : sh.m * G.N ≤ k ^ 2 * G.N := Nat.mul_le_mul_right G.N hm
  have h9 : 2 * k ^ 2 * G.N = 2 * (k ^ 2 * G.N) := by ring
  omega

/-- Every tag is at most `H + 2m + k`. -/
theorem tag_le (H : ℕ) (e : Item k G sh) : tag sh H e ≤ H + 2 * sh.m + k := by
  have hm := m_pos sh
  cases e with
  | source => simp [tag]
  | edge a xy => simp only [tag]; omega
  | carry a q => simp only [tag]; omega
  | left a x => simp only [tag]; omega
  | right a y => simp only [tag]; omega
  | sel i x => simp only [tag]; omega

/-- Every payload is at most `U + k (1 + C) Amax`. -/
theorem payload_le (B C : ℕ) (hk : 2 ≤ k) (e : Item k G sh) :
    payload sh B C e ≤ sh.U + k * (1 + C) * Amax G B := by
  have hA : ∀ i (x : G.V i), codeOf G B x ≤ Amax G B := fun i x => codeOf_le G B x
  have hmul : Amax G B + C * Amax G B ≤ k * (1 + C) * Amax G B := by
    have h1 : Amax G B ≤ k * Amax G B := Nat.le_mul_of_pos_left _ (n := k) (by omega)
    have h2 : C * Amax G B ≤ k * (C * Amax G B) := Nat.le_mul_of_pos_left _ (n := k) (by omega)
    have h3 : k * (1 + C) * Amax G B = k * Amax G B + k * (C * Amax G B) := by ring
    omega
  cases e with
  | source => simp only [payload]; omega
  | edge a xy =>
      obtain ⟨⟨x, y⟩, _⟩ := xy
      simp only [payload]
      exact le_trans (add_le_add (hA _ x) (Nat.mul_le_mul_left C (hA _ y)))
        (le_trans hmul (Nat.le_add_left _ _))
  | carry a q =>
      simp only [payload]
      have := q.isLt
      omega
  | left a x => simp only [payload]; exact le_trans (hA _ x) (by omega)
  | right a y => simp only [payload]; exact le_trans (Nat.mul_le_mul_left C (hA _ y)) (by omega)
  | sel i x =>
      simp only [payload]
      have hdR : dR sh i ≤ k := by
        have := dL_add_dR sh i
        omega
      have h1 := add_le_add (dL_le sh i) (Nat.mul_le_mul_left C hdR)
      refine le_trans (Nat.mul_le_mul h1 (hA _ x)) ?_
      have h2 : (k + C * k) * Amax G B = k * (1 + C) * Amax G B := by ring
      rw [h2]
      omega

/-- **A bound on the total payload**: the number of items times the bound on a payload. -/
theorem sum_payload_le (B C : ℕ) (hk : 2 ≤ k) (hm : sh.m ≤ k ^ 2) :
    (∑ e : Item k G sh, payload sh B C e) ≤
      (1 + k ^ 2 * G.N ^ 2 + k ^ 2 * (sh.U + 1) + 2 * k ^ 2 * G.N + k * G.N) *
        (sh.U + k * (1 + C) * Amax G B) := by
  classical
  calc
    (∑ e : Item k G sh, payload sh B C e) ≤
        ∑ _e : Item k G sh, (sh.U + k * (1 + C) * Amax G B) :=
      Finset.sum_le_sum fun e _ => payload_le sh B C hk e
    _ = Fintype.card (Item k G sh) * (sh.U + k * (1 + C) * Amax G B) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le sh hk hm)

/-- **A bound on every size** `W * tag + payload`. -/
theorem d_le (H W B C : ℕ) (hk : 2 ≤ k) (e : Item k G sh) :
    W * tag sh H e + payload sh B C e ≤
      W * (H + 2 * sh.m + k) + (sh.U + k * (1 + C) * Amax G B) :=
  add_le_add (Nat.mul_le_mul_left W (tag_le sh H e)) (payload_le sh B C hk e)

/-- **A bound on the total size**: the number of items times the bound on a size. -/
theorem sum_d_le (H W B C : ℕ) (hk : 2 ≤ k) (hm : sh.m ≤ k ^ 2) :
    (∑ e : Item k G sh, (W * tag sh H e + payload sh B C e)) ≤
      (1 + k ^ 2 * G.N ^ 2 + k ^ 2 * (sh.U + 1) + 2 * k ^ 2 * G.N + k * G.N) *
        (W * (H + 2 * sh.m + k) + (sh.U + k * (1 + C) * Amax G B)) := by
  classical
  calc
    (∑ e : Item k G sh, (W * tag sh H e + payload sh B C e)) ≤
        ∑ _e : Item k G sh, (W * (H + 2 * sh.m + k) + (sh.U + k * (1 + C) * Amax G B)) :=
      Finset.sum_le_sum fun e _ => d_le sh H W B C hk e
    _ = Fintype.card (Item k G sh) *
        (W * (H + 2 * sh.m + k) + (sh.U + k * (1 + C) * Amax G B)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le sh hk hm)

end Bounds

end HasseStarForest.CliqueNetwork
