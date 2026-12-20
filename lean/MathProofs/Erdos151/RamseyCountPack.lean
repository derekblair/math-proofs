import MathProofs.Erdos151.RamseyPacked
import MathProofs.Erdos151.RamseyProfiles
import MathProofs.Erdos151.RamseyDoubleGraphs
import MathProofs.Erdos151.RamseyRename

/-! Packed profiles. The profile of a labeling is the size of the class of
every label of two or three marks, packed by the mask of the label in base 256
(`Cnt.packCls`); a configuration has the same kind of profile (`Cnt.packCfg`).
The image of a profile under a renaming of the marks moves every digit to the
mask of the image of its label (`Cnt.permute`), and a packed profile determines
the sizes of its classes (`Cnt.classSizes_of_pack`). -/
open Finset
open scoped Classical
namespace Erdos151
open Frozen

/-! ### Lists -/

/-- A function injective on a list gives a list without repetitions. -/
theorem List.Nodup.map_of_forall {α β : Type*} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons a l ih =>
      intro hnd hinj
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun m => h1 ?_, ih h2 fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨b, hb, hbf⟩ := List.mem_map.mp m
      have : a = b := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hbf.symm
      exact this ▸ hb

/-- Packing is additive over concatenation. -/
theorem Cnt.packL_append (b : ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    Cnt.packL b (l₁ ++ l₂) = Cnt.packL b l₁ + Cnt.packL b l₂ := by
  induction l₁ with
  | nil => simp [Cnt.packL]
  | cons p l ih => simp only [List.cons_append, Cnt.packL, ih, Nat.add_assoc]

/-- Packing depends on the entries only. -/
theorem Cnt.packL_map_congr (b : ℕ) {α : Type*} {l : List α} {f g : α → ℕ × ℕ}
    (h : ∀ x ∈ l, f x = g x) : Cnt.packL b (l.map f) = Cnt.packL b (l.map g) := by
  rw [List.map_congr_left h]

/-! ### Labels and masks -/

/-- The masks are the masks of the labels. -/
theorem Prof.masks_eq : Prof.masks = Prof.labs.map Finset.mask := by
  unfold Prof.masks
  rw [Prof.labels_eq]
  simp only [List.map_map, Function.comp_def]

/-- The masks are listed once. -/
theorem Prof.masks_nodup : Prof.masks.Nodup := by
  rw [Prof.masks_eq]
  exact Prof.labs_nodup.map (fun _ _ h => Finset.mask_inj h)

/-- Every mask is the mask of a label. -/
theorem Prof.exists_of_mem_masks {m : ℕ} (h : m ∈ Prof.masks) : ∃ c ∈ Prof.labs, Finset.mask c = m := by
  rw [Prof.masks_eq] at h
  obtain ⟨c, hc, hm⟩ := List.mem_map.mp h
  exact ⟨c, hc, hm⟩

/-- The labels of two marks, in the order of the pairs of marks. -/
theorem Prof.labs_take15 : Prof.labs.take 15 = Multi.pairs.map fun p => ({p.1, p.2} : Finset (Fin 6)) := by
  decide +kernel

/-- The labels are the fifteen pairs followed by the twenty triples. -/
theorem Prof.labs_split : Prof.labs = (Multi.pairs.map fun p => ({p.1, p.2} : Finset (Fin 6))) ++
    Prof.labs.drop 15 := by
  rw [← Prof.labs_take15, List.take_append_drop]

/-- The mask of a pair of distinct marks is the sum of the powers of two of its marks. -/
theorem Finset.mask_pair {a b : Fin 6} (h : a ≠ b) : Finset.mask {a, b} = 2 ^ (a : ℕ) + 2 ^ (b : ℕ) := by
  rw [Finset.mask_eq_sum, Finset.sum_pair h]

/-! ### Profiles -/

/-- The profile of a labeling: the sizes of the classes of the labels of two or
three marks, by the mask of the label. -/
def Cnt.packCls (L : Fin 34 → Finset (Fin 6)) : ℕ :=
  Cnt.packL 256 (Prof.labs.map fun c => (Finset.mask c, (cls L c).card))

/-- The profile of a configuration: the sizes of its classes, by the mask of the label. -/
def Cnt.packCfg (cfg : Config) : ℕ :=
  Cnt.packL 256 (Prof.labs.map fun c => (Finset.mask c, cfg.count c))

/-- The sizes at the pairs of a list, by the mask of the pair. -/
def Cnt.packPairs (ν : Fin 6 → Fin 6 → ℕ) (ps : List (Fin 6 × Fin 6)) : ℕ :=
  Cnt.packL 256 (ps.map fun p => (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ), ν p.1 p.2))

/-- The first pair carries its size at its mask, then the rest. -/
theorem Cnt.packPairs_cons (ν : Fin 6 → Fin 6 → ℕ) (p : Fin 6 × Fin 6) (ps : List (Fin 6 × Fin 6)) :
    Cnt.packPairs ν (p :: ps) = ν p.1 p.2 * 256 ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ)) + Cnt.packPairs ν ps :=
  rfl

/-- The image of a packed profile under a renaming of the marks. -/
def Cnt.permute (f : Fin 6 → Fin 6) (x : ℕ) : ℕ :=
  Cnt.packL 256 (Prof.masks.map fun m => (Prof.imageMask f m, Cnt.dig 256 x m))

/-- The image of a packed profile under a renaming of the marks, as the sum over
the labels in the order of `Prof.labels`: the same sum as `Cnt.permute`, written
out so that the kernel does not recurse. -/
def Cnt.permuteN (f : Fin 6 → Fin 6) (x : ℕ) : ℕ :=
  (Cnt.dig 256 x 3 * 256 ^ Prof.imageMask f 3 +
    (Cnt.dig 256 x 5 * 256 ^ Prof.imageMask f 5 +
    (Cnt.dig 256 x 9 * 256 ^ Prof.imageMask f 9 +
    (Cnt.dig 256 x 17 * 256 ^ Prof.imageMask f 17 +
    (Cnt.dig 256 x 33 * 256 ^ Prof.imageMask f 33 +
    (Cnt.dig 256 x 6 * 256 ^ Prof.imageMask f 6 +
    (Cnt.dig 256 x 10 * 256 ^ Prof.imageMask f 10 +
    (Cnt.dig 256 x 18 * 256 ^ Prof.imageMask f 18 +
    (Cnt.dig 256 x 34 * 256 ^ Prof.imageMask f 34 +
    (Cnt.dig 256 x 12 * 256 ^ Prof.imageMask f 12 +
    (Cnt.dig 256 x 20 * 256 ^ Prof.imageMask f 20 +
    (Cnt.dig 256 x 36 * 256 ^ Prof.imageMask f 36 +
    (Cnt.dig 256 x 24 * 256 ^ Prof.imageMask f 24 +
    (Cnt.dig 256 x 40 * 256 ^ Prof.imageMask f 40 +
    (Cnt.dig 256 x 48 * 256 ^ Prof.imageMask f 48 +
    (Cnt.dig 256 x 7 * 256 ^ Prof.imageMask f 7 +
    (Cnt.dig 256 x 11 * 256 ^ Prof.imageMask f 11 +
    (Cnt.dig 256 x 19 * 256 ^ Prof.imageMask f 19 +
    (Cnt.dig 256 x 35 * 256 ^ Prof.imageMask f 35 +
    (Cnt.dig 256 x 13 * 256 ^ Prof.imageMask f 13 +
    (Cnt.dig 256 x 21 * 256 ^ Prof.imageMask f 21 +
    (Cnt.dig 256 x 37 * 256 ^ Prof.imageMask f 37 +
    (Cnt.dig 256 x 25 * 256 ^ Prof.imageMask f 25 +
    (Cnt.dig 256 x 41 * 256 ^ Prof.imageMask f 41 +
    (Cnt.dig 256 x 49 * 256 ^ Prof.imageMask f 49 +
    (Cnt.dig 256 x 14 * 256 ^ Prof.imageMask f 14 +
    (Cnt.dig 256 x 22 * 256 ^ Prof.imageMask f 22 +
    (Cnt.dig 256 x 38 * 256 ^ Prof.imageMask f 38 +
    (Cnt.dig 256 x 26 * 256 ^ Prof.imageMask f 26 +
    (Cnt.dig 256 x 42 * 256 ^ Prof.imageMask f 42 +
    (Cnt.dig 256 x 50 * 256 ^ Prof.imageMask f 50 +
    (Cnt.dig 256 x 28 * 256 ^ Prof.imageMask f 28 +
    (Cnt.dig 256 x 44 * 256 ^ Prof.imageMask f 44 +
    (Cnt.dig 256 x 52 * 256 ^ Prof.imageMask f 52 +
    (Cnt.dig 256 x 56 * 256 ^ Prof.imageMask f 56 +
    0)))))))))))))))))))))))))))))))))))

/-- The written-out image is the image. -/
theorem Cnt.permuteN_eq (f : Fin 6 → Fin 6) (x : ℕ) : Cnt.permuteN f x = Cnt.permute f x := rfl

/-- The profile of a labeling is the sizes at the pairs, then the sizes at the triples. -/
theorem Cnt.packCls_split (L : Fin 34 → Finset (Fin 6)) :
    Cnt.packCls L = Cnt.packPairs (fun a b => (cls L {a, b}).card) Multi.pairs +
      Cnt.packL 256 ((Prof.labs.drop 15).map fun c => (Finset.mask c, (cls L c).card)) := by
  unfold Cnt.packCls Cnt.packPairs
  rw [Prof.labs_split, List.map_append, Cnt.packL_append, List.map_map]
  refine congrArg₂ (· + ·) (Cnt.packL_map_congr 256 ?_) rfl
  intro p hp
  exact Prod.ext (Finset.mask_pair (Multi.pairs_ne p hp)) rfl

/-- A size of a class is below the base. -/
theorem Cnt.card_lt (S : Finset (Fin 34)) : S.card < 256 := by
  have := Finset.card_le_univ (s := S)
  simp only [Fintype.card_fin] at this
  omega

/-- The keys of the list of labels with sizes are the masks. -/
theorem Cnt.keys_labs (f : Finset (Fin 6) → ℕ) :
    Cnt.keys (Prof.labs.map fun c => (Finset.mask c, f c)) = Prof.labs.map Finset.mask := by
  simp [Cnt.keys]

/-- The digit of the profile of a labeling at the mask of a label is the size of its class. -/
theorem Cnt.dig_packCls (L : Fin 34 → Finset (Fin 6)) {c : Finset (Fin 6)} (hc : c ∈ Prof.labs) :
    Cnt.dig 256 (Cnt.packCls L) (Finset.mask c) = (cls L c).card := by
  unfold Cnt.packCls
  refine Cnt.dig_packL_mem 256 (by norm_num) _ ?_ ?_ (Finset.mask c, (cls L c).card) ?_
  · rw [Cnt.keys_labs]
    exact Prof.labs_nodup.map (fun _ _ h => Finset.mask_inj h)
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨d, _, hd⟩ := hp
    rw [← hd]
    show (cls L d).card < 256
    exact Cnt.card_lt _
  · exact List.mem_map_of_mem hc

/-- The digit of the profile of a configuration at the mask of a label is the
size of its class, when every size is below the base. -/
theorem Cnt.dig_packCfg {cfg : Config} (h : ∀ c ∈ Prof.labs, cfg.count c < 256) {c : Finset (Fin 6)}
    (hc : c ∈ Prof.labs) : Cnt.dig 256 (Cnt.packCfg cfg) (Finset.mask c) = cfg.count c := by
  unfold Cnt.packCfg
  refine Cnt.dig_packL_mem 256 (by norm_num) _ ?_ ?_ (Finset.mask c, cfg.count c) ?_
  · rw [Cnt.keys_labs]
    exact Prof.labs_nodup.map (fun _ _ h => Finset.mask_inj h)
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨d, hd, hdp⟩ := hp
    rw [← hdp]
    show cfg.count d < 256
    exact h d hd
  · exact List.mem_map_of_mem hc

/-- A renaming of the marks moves the digit of a mask to the mask of the image of its label. -/
theorem Cnt.dig_permute {f : Fin 6 → Fin 6} (hf : Function.Bijective f) (x : ℕ) {m : ℕ}
    (hm : m ∈ Prof.masks) : Cnt.dig 256 (Cnt.permute f x) (Prof.imageMask f m) = Cnt.dig 256 x m := by
  unfold Cnt.permute
  refine Cnt.dig_packL_mem 256 (by norm_num) _ ?_ ?_ (Prof.imageMask f m, Cnt.dig 256 x m) ?_
  · simp only [Cnt.keys, List.map_map, Function.comp_def]
    refine List.Nodup.map_of_forall Prof.masks_nodup ?_
    intro m₁ hm₁ m₂ hm₂ e
    obtain ⟨c, hc, hcm⟩ := Prof.exists_of_mem_masks hm₁
    obtain ⟨c', hc', hcm'⟩ := Prof.exists_of_mem_masks hm₂
    have e2 : (c.image f : Finset (Fin 6)) = c'.image f :=
      Finset.mask_inj (by rw [← Prof.imageMask_mask f hf c, ← Prof.imageMask_mask f hf c', hcm, hcm', e])
    have e3 : c = c' := by
      apply Finset.ext
      intro a
      have h4 : f a ∈ c.image f ↔ f a ∈ c'.image f := by rw [e2]
      simp only [Finset.mem_image, hf.injective.eq_iff] at h4
      simpa using h4
    rw [← hcm, ← hcm', e3]
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨d, _, hd⟩ := hp
    rw [← hd]
    exact Nat.mod_lt _ (by norm_num)
  · exact List.mem_map_of_mem hm

/-- The sizes of the classes follow from a packed profile: when the profile of a
labeling is the image of the profile of a configuration under a renaming, the
class of a label has the size that the configuration gives to the label under
the inverse renaming. -/
theorem Cnt.classSizes_of_pack {L : Fin 34 → Finset (Fin 6)} {cfg : Config} {σ : Fin 6 ≃ Fin 6}
    (h : Cnt.packCls L = Cnt.permute σ (Cnt.packCfg cfg)) (h256 : ∀ c ∈ Prof.labs, cfg.count c < 256) :
    ∀ d ∈ Prof.labs, (cls L d).card = cfg.count (d.image σ.symm) := by
  intro d hd
  have hcard : (d.image σ.symm : Finset (Fin 6)).card = d.card :=
    Finset.card_image_of_injective _ σ.symm.injective
  have hd2 : d.image σ.symm ∈ Prof.labs := by
    refine Prof.mem_labs (c := d.image σ.symm) ?_
    have hc := Prof.labs_card d hd
    omega
  have hm : Finset.mask (d.image σ.symm) ∈ Prof.masks := by
    rw [Prof.masks_eq]
    exact List.mem_map_of_mem hd2
  have himg : ((d.image σ.symm : Finset (Fin 6)).image σ) = d := by
    have h1 := image_symm_image σ.symm d
    rw [Equiv.symm_symm] at h1
    exact h1
  have hmask : Prof.imageMask (σ : Fin 6 → Fin 6) (Finset.mask (d.image σ.symm)) = Finset.mask d := by
    rw [Prof.imageMask_mask σ σ.bijective _, himg]
  rw [← Cnt.dig_packCls L hd, h, ← hmask, Cnt.dig_permute σ.bijective _ hm, Cnt.dig_packCfg h256 hd2]

end Erdos151
