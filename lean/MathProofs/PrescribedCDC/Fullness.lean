import MathProofs.PrescribedCDC.Contact

/-!
# Filling all 256 points without forming a fork

Count lines of each width for each profile. If more than sixteen line
indices are available in total at complementary widths, we can choose
the first coordinate of a sum, then use the same argument inside a line
to choose the second coordinate. The test ignores the relative labelling.
-/

namespace MarkedTreeCut.FivePalette
open Finset

def slice (f : Point → Nibble) (X : Finset Point) (t : Nibble) : Finset Point :=
  X.filter fun p => f p = t

def heavy (f : Point → Nibble) (X : Finset Point) (k : ℕ) : Finset Nibble :=
  univ.filter fun t => k < (slice f X t).card

theorem heavy_act_le (a : Row) (e : Rename) (k : ℕ) (f : Point → Nibble)
    (g : Nibble → Nibble) (hg : Function.Injective g)
    (hf : ∀ p, f (rename e p) = g (f p)) :
    (heavy f a.points k).card ≤ (heavy f (a.act e).points k).card := by
  rw [← card_image_of_injective _ hg]
  apply card_le_card
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  refine mem_filter.mpr ⟨mem_univ _,Nat.lt_of_lt_of_le (mem_filter.mp hu).2 ?_⟩
  rw [← card_image_of_injective _ (rename_inj e)]
  apply card_le_card
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨he,eq⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_image_of_mem _ he,by rw [hf,eq]⟩

theorem heavy_p (a : Row) (e : Rename) (k : ℕ) :
    (heavy pvec a.points k).card ≤ (heavy pvec (a.act e).points k).card := by
  apply heavy_act_le a e k pvec (component e 0)
    (Finite.injective_iff_surjective.mpr (component_onto e).1)
  intro p
  rw [← coords_parts p,rename_coords]
  rfl

theorem heavy_v (a : Row) (e : Rename) (k : ℕ) :
    (heavy vvec a.points k).card ≤ (heavy vvec (a.act e).points k).card := by
  apply heavy_act_le a e k vvec (component e 1)
    (Finite.injective_iff_surjective.mpr (component_onto e).2)
  intro p
  rw [← coords_parts p,rename_coords]
  rfl

theorem bound_line (f g : Point → Nibble)
    (sep : ∀ x y, f x = f y → g x = g y → x = y) (u : Nibble) :
    (slice f univ u).card ≤ 16 := by
  rw [← nibble_card,← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  · intro x hx y hy eq
    exact sep x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq

theorem coords_inj (p q : Point) (hp : pvec p = pvec q) (hv : vvec p = vvec q) :
    p = q := by rw [← coords_parts p,hp,hv,coords_parts]

def Wide (f g : Point → Nibble) (a b : Row) : Prop :=
  ∃ k : Fin 16, 16 < (heavy f a.points k.val).card + (heavy g b.points (15-k.val)).card

instance (f g : Point → Nibble) (a b : Row) : Decidable (Wide f g a b) := by
  unfold Wide
  infer_instance

theorem fill {f g : Point → Nibble} {a b : Row} (w : Wide f g a b)
    (h : Point → Nibble) (l r : Point → Point) (il : Function.Injective l)
    (ir : Function.Injective r) (lh : ∀ p, h (l p) = f p)
    (rh : ∀ z q, h (z-r q) = h z - g q)
    (bound : ∀ u, (slice h univ u).card ≤ 16)
    (take : ∀ p ∈ a.points, ∀ q ∈ b.points, l p + r q ∈ (a.join b).points) :
    (a.join b).points = univ := by
  obtain ⟨k,hk⟩ := w
  apply eq_univ_of_forall
  intro z
  have ie : Function.Injective (fun v => h z - v) := fun _ _ eq => sub_right_injective eq
  rw [← card_image_of_injective (heavy g _ _) ie] at hk
  obtain ⟨u,hu,hv⟩ := overlap (subset_univ (heavy f a.points k.val))
    (subset_univ ((heavy g b.points (15-k.val)).image (fun v => h z - v)))
    (by rw [card_univ,nibble_card]; exact hk)
  obtain ⟨v,heavyV,rfl⟩ := mem_image.mp hv
  let X := slice f a.points (h z-v)
  let Y := slice g b.points v
  have hx : k.val < X.card := (mem_filter.mp hu).2
  have hy : 15-k.val < Y.card := (mem_filter.mp heavyV).2
  have subx : X.image l ⊆ slice h univ (h z-v) := by
    intro p hp
    obtain ⟨x,hxx,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(lh x).trans (mem_filter.mp hxx).2⟩
  have suby : Y.image (fun y => z-r y) ⊆ slice h univ (h z-v) := by
    intro p hp
    obtain ⟨y,hyy,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,by rw [rh,(mem_filter.mp hyy).2]⟩
  have iz : Function.Injective (fun q => z-r q) := fun _ _ eq => ir (sub_right_injective eq)
  obtain ⟨p,hp,hq⟩ := overlap subx suby (by
    rw [card_image_of_injective _ il,card_image_of_injective _ iz]
    have := bound (h z-v)
    omega)
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hyy,eq⟩ := mem_image.mp hq
  rw [← eq_sub_iff_add_eq.mp eq.symm]
  exact take x (mem_filter.mp hxx).1 y (mem_filter.mp hyy).1

theorem il4 : Function.Injective (map4 Lmap) :=
  fun _ _ eq => funext fun i => l_inj (congrFun eq i)

theorem ir4 : Function.Injective (map4 Rmap) :=
  fun _ _ eq => funext fun i => r_inj (congrFun eq i)

theorem fill_pv {a b : Row} (w : Wide pvec vvec a b) : (a.join b).points = univ := by
  apply fill w vvec (map4 Lmap) (map4 Rmap) il4 ir4 (fun _ => rfl) (fun _ _ => rfl)
    (bound_line vvec pvec (fun p q hv hp => coords_inj p q hp hv))
  intro p hp q hq
  exact mem_union_left _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩)

theorem fill_vv {a b : Row} (w : Wide vvec vvec a b) (s : b.Stable) :
    (a.join b).points = univ := by
  have inj : Function.Injective twist := Function.LeftInverse.injective twice
  have right (z q : Point) : pvec (z-map4 Rmap (twist q)) = pvec z - vvec q := by
    have id : ∀ x : Color, (Rmap (swapMap x)).1 = x.2 := by decide
    funext i
    change (z i).1 - (Rmap (swapMap (q i))).1 = (z i).1 - (q i).2
    rw [id]
  apply fill w pvec (map4 Lmap) (map4 Rmap ∘ twist) il4 (ir4.comp inj)
    (fun _ => rfl) right (bound_line pvec vvec coords_inj)
  intro p hp q hq
  exact mem_union_left _ (mem_image.mpr ⟨(p,twist q),mem_product.mpr ⟨hp,s _ hq⟩,rfl⟩)

def Full (a b : Row) : Prop :=
  Wide pvec vvec a b ∨ Wide vvec pvec a b ∨ Wide vvec vvec a b

instance (a b : Row) : Decidable (Full a b) := by unfold Full; infer_instance

theorem Full.join {a b : Row} (h : Full a b) (sa : a.Stable) (sb : b.Stable)
    (e : Rename) : (a.join (b.act e)).points = univ := by
  rcases h with ⟨k,hk⟩|⟨k,hk⟩|⟨k,hk⟩
  · exact fill_pv ⟨k,Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (heavy_v b e _) _)⟩
  · rw [join_comm_stable sa (sb.act e)]
    apply fill_pv
    refine ⟨⟨15-k.val,by omega⟩,?_⟩
    change 16 < (heavy pvec (b.act e).points (15-k.val)).card +
      (heavy vvec a.points (15-(15-k.val))).card
    rw [show 15-(15-k.val)=k.val by omega,Nat.add_comm]
    exact Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (heavy_p b e _) _)
  · exact fill_vv ⟨k,Nat.lt_of_lt_of_le hk (Nat.add_le_add_left (heavy_v b e _) _)⟩ (sb.act e)

end MarkedTreeCut.FivePalette
