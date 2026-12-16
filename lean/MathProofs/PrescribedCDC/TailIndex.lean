import MathProofs.PrescribedCDC.LeafInverse
import MathProofs.PrescribedCDC.TailGridFacts

/-!
# Point indices of sums, forks and relabellings

The thin-join certificate names a point by its index `16*u + v`. A sum of
points has the exclusive or of their indices, the two fork maps permute
indices by fixed formulas, and a relabelling acts on each nibble on its
own. A point is in a join exactly when, for some point of the left
operand, a point determined by the two lies in the right operand.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset Packed

set_option maxRecDepth 4096

theorem nibble_add : ∀ u v : Nibble, nibble (u + v) = nibble u ^^^ nibble v := by
  decide +kernel

theorem index_lmap : ∀ p : Point, index (map4 Lmap p) = 16 * (index p % 16) + index p / 16 := by
  decide +kernel

theorem index_rmap : ∀ p : Point,
    index (map4 Rmap p) = 16 * (index p / 16 ^^^ index p % 16) + index p % 16 := by
  decide +kernel

theorem index_fromIndex : ∀ z : Fin 256, index (fromIndex z.val) = z.val := by
  decide +kernel

theorem nibble_lt (u : Nibble) : nibble u < 16 := (nibble_ok u).1

theorem index_lt (p : Point) : index p < 256 := (checkIndex p).1

theorem index_twist (p : Point) : index (twist p) = mate (index p) := (checkIndex p).2

theorem index_div (p : Point) : index p / 16 = nibble (pvec p) := by
  unfold index
  have := nibble_lt (vvec p)
  omega

theorem index_mod (p : Point) : index p % 16 = nibble (vvec p) := by
  unfold index
  have := nibble_lt (vvec p)
  omega

theorem point_of_index (p : Point) : coords (bits (index p / 16)) (bits (index p % 16)) = p := by
  rw [index_div, index_mod, (nibble_ok _).2, (nibble_ok _).2, coords_parts]

theorem index_inj {p q : Point} (h : index p = index q) : p = q := by
  rw [← point_of_index p, ← point_of_index q, h]

theorem index_onto {z : ℕ} (hz : z < 256) : ∃ p : Point, index p = z :=
  ⟨fromIndex z, index_fromIndex ⟨z, hz⟩⟩

theorem split_xor {a b c d : ℕ} (hc : c < 16) (hd : d < 16) :
    (16 * a + c) ^^^ (16 * b + d) = 16 * (a ^^^ b) + (c ^^^ d) := by
  have h1 := div16_xor (16 * a + c) (16 * b + d)
  have h2 := mod16_xor (16 * a + c) (16 * b + d)
  rw [show (16 * a + c) / 16 = a by omega, show (16 * b + d) / 16 = b by omega] at h1
  rw [show (16 * a + c) % 16 = c by omega, show (16 * b + d) % 16 = d by omega] at h2
  rw [← h1, ← h2, Nat.div_add_mod]

theorem index_add (p q : Point) : index (p + q) = index p ^^^ index q := by
  unfold index
  rw [show pvec (p + q) = pvec p + pvec q from rfl, show vvec (p + q) = vvec p + vvec q from rfl,
    nibble_add, nibble_add, split_xor (nibble_lt _) (nibble_lt _)]

/-! ## Forks -/

theorem add_self_point (p : Point) : p + p = 0 :=
  funext fun i => (by decide : ∀ c : Color, c + c = 0) (p i)

theorem rmap_twice (w : Point) : map4 Rmap (map4 Rmap w) = w := funext fun i => r2 (w i)

/-- The right input of a fork with a given output and left input. -/
theorem forkOne_eq_iff (x w P : Point) : forkOne (x, w) = P ↔ w = map4 Rmap (P + map4 Lmap x) := by
  unfold forkOne
  dsimp only
  constructor
  · rintro rfl
    rw [add_comm (map4 Lmap x), add_assoc, add_self_point, add_zero, rmap_twice]
  · rintro rfl
    rw [rmap_twice, add_comm P, ← add_assoc, add_self_point, zero_add]

theorem mem_joinPoints (X Y : Finset Point) (P : Point) :
    P ∈ joinPoints X Y ↔ (∃ x ∈ X, map4 Rmap (P + map4 Lmap x) ∈ Y) ∨
      (∃ x ∈ X, map4 Rmap (twist P + map4 Lmap x) ∈ Y) := by
  unfold joinPoints
  rw [mem_union, mem_image, mem_image]
  apply or_congr
  · constructor
    · rintro ⟨⟨x, w⟩, hxw, he⟩
      obtain ⟨hx, hw⟩ := mem_product.mp hxw
      refine ⟨x, hx, ?_⟩
      rw [← (forkOne_eq_iff x w P).mp he]
      exact hw
    · rintro ⟨x, hx, hw⟩
      exact ⟨(x, map4 Rmap (P + map4 Lmap x)), mem_product.mpr ⟨hx, hw⟩,
        (forkOne_eq_iff _ _ _).mpr rfl⟩
  · constructor
    · rintro ⟨⟨x, w⟩, hxw, he⟩
      obtain ⟨hx, hw⟩ := mem_product.mp hxw
      have h : forkOne (x, w) = twist P := by
        rw [← he]
        exact (twice _).symm
      refine ⟨x, hx, ?_⟩
      rw [← (forkOne_eq_iff x w _).mp h]
      exact hw
    · rintro ⟨x, hx, hw⟩
      refine ⟨(x, map4 Rmap (twist P + map4 Lmap x)), mem_product.mpr ⟨hx, hw⟩, ?_⟩
      change twist (forkOne (x, map4 Rmap (twist P + map4 Lmap x))) = P
      rw [(forkOne_eq_iff _ _ _).mpr rfl, twice]

/-! ## Relabellings -/

theorem index_rename (e : Rename) (p : Point) :
    index (rename e.symm p) = 16 * nibble (component e.symm 0 (bits (index p / 16))) +
      nibble (component e.symm 1 (bits (index p % 16))) := by
  rw [index_div, index_mod, (nibble_ok _).2, (nibble_ok _).2]
  conv => lhs; rw [← coords_parts p, rename_coords]
  rfl

theorem mem_act (b : Row) (e : Rename) (p : Point) :
    p ∈ (b.act e).points ↔ rename e.symm p ∈ b.points := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [rename_inv]
  · intro h
    exact mem_image.mpr ⟨_, h, by
      rw [show rename e (rename e.symm p) = rename e.symm.symm (rename e.symm p) from rfl,
        rename_inv]⟩

end MarkedTreeCut.FivePalette.Register.Tail
