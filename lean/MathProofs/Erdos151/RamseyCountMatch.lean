import MathProofs.Erdos151.RamseyCountEnum
import MathProofs.Erdos151.RamseyCountLabels

/-! From the enumeration of the profiles to the representatives.

The key of a labeling packs the sizes of the classes of all labels, by the mask
of the label in base 256. `Cnt.Refuted m K` says that no labeling with the key
`K` passes the frozen test with at most `m` ordered edges. A representative
refutes its own key when the kernel has checked its tree of cases and no leaf
uses the lower bound on the edge total (`Rep.dead`): every other row holds at
each smaller total. The image of a refuted key under a renaming of the marks is
refuted (`Cnt.Dead.image`). The enumeration with
fixed degrees therefore needs one representative and one renaming per profile
(`Cnt.matchAll`), not the list of all images of the representatives. When every
profile of the enumeration is matched, no labeling with these sizes of the
private groups and these labels of at least three marks passes (`Cnt.Group.no_labeling`). -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-! ### Leaves at a smaller edge total -/

/-- A row other than the lower bound on the edge total. -/
def Row.upper {n : ℕ} : Row n → Bool
  | .pos .total => false
  | _ => true

/-- The configuration with another ordered edge total. -/
def Config.at (cfg : Config) (m : ℕ) : Config := ⟨cfg.labels, cfg.sizes, m⟩

/-- The coefficients of a row do not depend on the edge total. -/
theorem Row.coeff_at (cfg : Config) (m : ℕ) (e : Row cfg.n) :
    (Row.row (cfg.at m) e).coeff = (Row.row cfg e).coeff := by
  cases e <;> rfl

/-- The bound of a row other than the lower total does not decrease when the total decreases. -/
theorem Row.bound_at {cfg : Config} {m : ℕ} (h : m ≤ cfg.total) (e : Row cfg.n) (hu : e.upper = true) :
    (Row.row cfg e).bound ≤ (Row.row (cfg.at m) e).bound := by
  cases e with
  | pos k =>
    cases k <;> first
      | exact le_refl _
      | exact Bool.noConfusion hu
  | neg k =>
    cases k <;> first
      | exact le_refl _
      | exact neg_le_neg (Int.ofNat_le.mpr h)

/-- A certificate stays valid when the coefficients stay and no bound decreases. -/
theorem Farkas.check_mono {ι α : Type*} (U : List ι) (l : List α) (f g : α → FRow ι) (q : α → ℤ)
    (hc : ∀ a ∈ l, (g a).coeff = (f a).coeff) (hb : ∀ a ∈ l, (f a).bound ≤ (g a).bound)
    (h : Farkas.check U (l.map fun a => (f a, q a)) = true) :
    Farkas.check U (l.map fun a => (g a, q a)) = true := by
  simp only [Farkas.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map] at h ⊢
  obtain ⟨⟨hmul, hcomb⟩, hpos⟩ := h
  refine ⟨⟨hmul, ?_⟩, ?_⟩
  · intro p hp
    refine le_of_eq_of_le ?_ (hcomb p hp)
    unfold Farkas.combinedAt
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    exact congrArg (fun c => q a * c p) (hc a ha)
  · refine lt_of_lt_of_le hpos ?_
    unfold Farkas.bounds
    rw [List.map_map, List.map_map]
    exact List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hb a ha) (hmul a ha)

/-- The well-formedness of a kind does not depend on the edge total. -/
theorem Kind.ok_at (cfg : Config) (m : ℕ) (k : Kind cfg.n) : Kind.ok (cfg.at m) k = Kind.ok cfg k := by
  cases k with
  | pair i j d => cases d <;> rfl
  | _ => rfl

/-- A checked leaf without the lower total is checked at every smaller edge total. -/
theorem Leaf.check_at {cfg : Config} {m : ℕ} (h : m ≤ cfg.total) {path : List (Row cfg.n)}
    {entries : List (Row cfg.n × ℤ)} (hu : (entries.all fun e => e.1.upper) = true)
    (hc : Leaf.check cfg path entries = true) :
    Leaf.check (cfg.at m) path entries = true := by
  obtain ⟨hok, hf⟩ := Bool.and_eq_true _ _ |>.mp hc
  rw [List.all_eq_true] at hu
  have hok' : Leaf.okPart (cfg.at m) path entries = Leaf.okPart cfg path entries :=
    congrArg (List.all entries) (funext fun e =>
      congrArg (fun b => e.1.plain && b && (e.1.kind.base || path.any fun r => r = .pos e.1.kind))
        (Kind.ok_at cfg m e.1.kind))
  exact Bool.and_eq_true _ _ |>.mpr ⟨hok'.trans hok,
    Farkas.check_mono cfg.unknownList entries (fun e => Row.row cfg e.1)
      (fun e => Row.row (cfg.at m) e.1) (fun e => e.2) (fun e _ => Row.coeff_at cfg m e.1)
      (fun e he => Row.bound_at h e.1 (hu e he)) hf⟩

/-- The leaves of a tree do not depend on the edge total. -/
theorem Tree.leaves_at (cfg : Config) (m : ℕ) (t : Tree cfg.n) :
    ∀ path : List (Row cfg.n), Tree.leaves (cfg.at m) path t = Tree.leaves cfg path t := by
  induction t with
  | leaf entries => intro path; rfl
  | alt b i T touched quiet ih1 ih2 =>
    intro path
    exact congrArg₂ (· ++ ·) (ih1 _) (ih2 _)
  | split i j k below above ih1 ih2 =>
    intro path
    exact congrArg₂ (· ++ ·) (ih1 _) (ih2 _)

/-- The well-formedness of a tree does not depend on the edge total. -/
theorem Tree.wellFormed_at (cfg : Config) (m : ℕ) (t : Tree cfg.n) :
    Tree.wellFormed (cfg.at m) t = Tree.wellFormed cfg t := by
  induction t with
  | leaf entries => rfl
  | alt b i T touched quiet ih1 ih2 =>
    exact congrArg₂ (fun x y => decide (cfg.lab b = ∅ ∧ (cfg.lab i).card = 2 ∧
      T = cfg.insideList (cfg.lab i)) && x && y) ih1 ih2
  | split i j k below above ih1 ih2 => exact congrArg₂ (· && ·) ih1 ih2

/-- The classes match a configuration at every edge total. -/
theorem ClassMatch.at {cfg : Config} (h : ClassMatch L cfg) (m : ℕ) : ClassMatch L (cfg.at m) :=
  ⟨h.1, h.2, h.3⟩

/-! ### Refuted keys -/

/-- No labeling whose class of every label has the size that the digit of `K` at
the mask of the label gives passes the frozen test with at most `m` ordered edges. -/
def Cnt.Refuted (m K : ℕ) : Prop :=
  ∀ (X : Fin 34 → Finset (Fin 34)) (L : Fin 34 → Finset (Fin 6)),
    layerTest 9 6 30 118 134 X L false = true → (∑ i, (X i).card) ≤ m →
    (∀ c : Finset (Fin 6), (cls L c).card = Cnt.dig 256 K (Finset.mask c)) → False

/-- A list of masks with sizes: distinct masks of sets of marks, and sizes below the base. -/
def Cnt.Sparse (S : List (ℕ × ℕ)) : Prop :=
  (Cnt.keys S).Nodup ∧ (∀ p ∈ S, ∃ c : Finset (Fin 6), Finset.mask c = p.1) ∧ Cnt.digitsBelow 256 S

/-- A list of masks with sizes whose packed key is refuted. -/
def Cnt.Dead (m : ℕ) (S : List (ℕ × ℕ)) : Prop := Cnt.Sparse S ∧ Cnt.Refuted m (Cnt.packL 256 S)

/-- The size that two lists give to a mask is the digit of the packed list of pairs. -/
theorem Config.sizesOf_eq_dig : ∀ (l s : List ℕ), l.length = s.length → l.Nodup → (∀ x ∈ s, x < 256) →
    ∀ c, Config.sizesOf l s c = Cnt.dig 256 (Cnt.packL 256 (l.zip s)) c := by
  intro l s hl hnd hs c
  have hk : Cnt.keys (l.zip s) = l := by
    unfold Cnt.keys
    exact List.map_fst_zip (le_of_eq hl)
  have hd : Cnt.digitsBelow 256 (l.zip s) := fun p hp => hs _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2
  by_cases hc : c ∈ l
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have his : i < s.length := hl ▸ hi
    rw [Config.sizesOf_get hnd s i hi]
    have hm : (l[i], s[i]) ∈ l.zip s := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi, his], by simp⟩
    rw [Cnt.dig_packL_mem 256 (by norm_num) _ (hk.symm ▸ hnd) hd _ hm]
    simp [List.getD, his]
  · rw [Config.sizesOf_zero l s c (fun x hx e => hc (e ▸ hx)),
      Cnt.dig_packL_not 256 (by norm_num) _ (hk.symm ▸ hnd) hd c (hk.symm ▸ hc)]

/-- A representative with a checked tree refutes its key when no leaf uses the lower total. -/
theorem Rep.dead_tree {cfg : Config} (t : Tree cfg.n) (plain : cfg.plainE)
    (well : t.wellFormed cfg = true)
    (checked : ∀ l ∈ t.leaves cfg [], Leaf.check cfg l.1 l.2 = true)
    (upper : ∀ l ∈ t.leaves cfg [], (l.2.all fun e => e.1.upper) = true) {ms ss : List ℕ} (hms : cfg.labels.map Finset.mask = ms)
    (hss : cfg.sizes = ss) (hb : (ss.all fun x => Nat.blt x 256) = true) :
    Cnt.Dead cfg.total (ms.zip ss) := by
  subst hms hss
  have hs : ∀ x ∈ cfg.sizes, x < 256 := by
    intro x hx
    rw [List.all_eq_true] at hb
    exact Nat.blt_eq.mp (hb x hx)
  have hnd : (cfg.labels.map Finset.mask).Nodup := plain.1.map fun _ _ h => Finset.mask_inj h
  have hlen : (cfg.labels.map Finset.mask).length = cfg.sizes.length := by
    rw [List.length_map]; exact plain.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold Cnt.keys
    rw [List.map_fst_zip (le_of_eq hlen)]
    exact hnd
  · intro p hp
    obtain ⟨c, _, hc⟩ := List.mem_map.mp (List.of_mem_zip (a := p.1) (b := p.2) hp).1
    exact ⟨c, hc⟩
  · exact fun p hp => hs _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2
  · intro X L ok hm hc
    have r := residual_of_layer ok
    have hcount : ∀ c, (cls L c).card = cfg.count c := fun c => by
      rw [hc c]
      exact (Config.sizesOf_eq_dig _ _ hlen hnd hs _).symm
    have seen : SeesRows r.graph L := fun x i hi => by
      obtain ⟨y, hy, hx⟩ := (conditions ok).2.2.2.1 x i hi
      exact ⟨y, mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩⟩
    have fits : ClassMatch L cfg :=
      ⟨by rw [Frozen.blank_cls]; exact hcount ∅, fun a => by rw [Frozen.group_cls]; exact hcount {a},
        fun c _ => hcount c⟩
    have mass := r.mass_eq
    generalize (∑ i, (X i).card) = k at hm mass
    refine Tree.sound (cfg := cfg.at k)
      ((fits.at k).ctx plain (of_layer r ok) (covers_blanks ok) seen mass) ok r rfl t []
      ((Tree.wellFormed_at cfg _ t).trans well) ?_ (fun _ h => absurd h List.not_mem_nil)
    intro l hl
    have hl' : l ∈ t.leaves cfg [] := (Tree.leaves_at cfg _ t []) ▸ hl
    exact Leaf.check_at hm (upper l hl') (checked l hl')

/-- A representative with one checked leaf refutes its key when the leaf does not use the lower total. -/
theorem Rep.dead {cfg : Config} {leaf : List (Row cfg.n × ℤ)} (plain : cfg.plainE)
    (checked : Leaf.check cfg [] leaf = true) (upper : (leaf.all fun e => e.1.upper) = true)
    {ms ss : List ℕ} (hms : cfg.labels.map Finset.mask = ms)
    (hss : cfg.sizes = ss) (hb : (ss.all fun x => Nat.blt x 256) = true) :
    Cnt.Dead cfg.total (ms.zip ss) :=
  Rep.dead_tree (.leaf leaf) plain rfl
    (fun l hl => by rw [List.mem_singleton.mp hl]; exact checked)
    (fun l hl => by rw [List.mem_singleton.mp hl]; exact upper) hms hss hb

/-! ### Renamings -/

/-- The image of a list of masks with sizes under a renaming. -/
def Cnt.image (f : Fin 6 → Fin 6) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  S.map fun p => (Prof.imageMask f p.1, p.2)

/-- The image of a refuted key under a renaming of the marks is refuted. -/
theorem Cnt.Dead.image {m : ℕ} {S : List (ℕ × ℕ)} (h : Cnt.Dead m S) {f : Fin 6 → Fin 6}
    (hf : Function.Bijective f) : Cnt.Refuted m (Cnt.packL 256 (Cnt.image f S)) := by
  obtain ⟨⟨hnd, hset, hdig⟩, href⟩ := h
  have hinj : ∀ c d : Finset (Fin 6), Prof.imageMask f (Finset.mask c) = Prof.imageMask f (Finset.mask d) →
      c = d := by
    intro c d e
    rw [Prof.imageMask_mask f hf, Prof.imageMask_mask f hf] at e
    exact Finset.image_injective hf.injective (Finset.mask_inj e)
  have hkeys : Cnt.keys (Cnt.image f S) = (Cnt.keys S).map (Prof.imageMask f) := by
    simp [Cnt.keys, Cnt.image, Function.comp_def]
  have hset' : ∀ x ∈ Cnt.keys S, ∃ c : Finset (Fin 6), Finset.mask c = x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hset p hp
  have hnd' : (Cnt.keys (Cnt.image f S)).Nodup := by
    rw [hkeys]
    refine List.Nodup.map_of_forall hnd ?_
    intro x hx y hy e
    obtain ⟨c, rfl⟩ := hset' x hx
    obtain ⟨d, rfl⟩ := hset' y hy
    rw [hinj c d e]
  have hdig' : Cnt.digitsBelow 256 (Cnt.image f S) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hdig q hq
  -- The digit of the image at the image of a label is the digit at the label.
  have hd : ∀ c : Finset (Fin 6), Cnt.dig 256 (Cnt.packL 256 (Cnt.image f S)) (Prof.imageMask f (Finset.mask c)) =
      Cnt.dig 256 (Cnt.packL 256 S) (Finset.mask c) := by
    intro c
    by_cases hc : Finset.mask c ∈ Cnt.keys S
    · obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hc
      rw [← hpc, Cnt.dig_packL_mem 256 (by norm_num) S hnd hdig p hp]
      exact Cnt.dig_packL_mem 256 (by norm_num) _ hnd' hdig' (Prof.imageMask f p.1, p.2)
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · rw [Cnt.dig_packL_not 256 (by norm_num) S hnd hdig _ hc]
      refine Cnt.dig_packL_not 256 (by norm_num) _ hnd' hdig' _ ?_
      rw [hkeys]
      intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      obtain ⟨d, rfl⟩ := hset' x hx
      exact hc (hinj d c e ▸ hx)
  intro X L ok hm hL
  let σ : Fin 6 ≃ Fin 6 := Equiv.ofBijective f hf
  refine href X (relabel L σ.symm) (layerTest_relabel L false σ.symm ok) hm ?_
  intro c
  rw [cls_relabel, Equiv.symm_symm, hL, ← hd c, Prof.imageMask_mask f hf]
  rfl

/-- The image of a mask under the renaming whose values are the digits of `w` in base eight. -/
def Cnt.imgM (w b : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.mod b 2) (Nat.pow 2 (Nat.mod w 8)))
  (Nat.add (Nat.mul (Nat.mod (Nat.div b 2) 2) (Nat.pow 2 (Nat.mod (Nat.div w 8) 8)))
  (Nat.add (Nat.mul (Nat.mod (Nat.div b 4) 2) (Nat.pow 2 (Nat.mod (Nat.div w 64) 8)))
  (Nat.add (Nat.mul (Nat.mod (Nat.div b 8) 2) (Nat.pow 2 (Nat.mod (Nat.div w 512) 8)))
  (Nat.add (Nat.mul (Nat.mod (Nat.div b 16) 2) (Nat.pow 2 (Nat.mod (Nat.div w 4096) 8)))
    (Nat.mul (Nat.mod (Nat.div b 32) 2) (Nat.pow 2 (Nat.mod (Nat.div w 32768) 8)))))))

/-- The value of the renaming coded by `w` at a mark. -/
def Cnt.val (w : ℕ) (a : Fin 6) : ℕ := w / 8 ^ (a : ℕ) % 8

/-- The digits of `w` are the six marks: every bit below six is the bit of a digit. -/
def Cnt.perm (w : ℕ) : Bool :=
  Nat.beq (Nat.lor (Nat.pow 2 (Nat.mod w 8)) (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div w 8) 8))
    (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div w 64) 8)) (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div w 512) 8))
    (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div w 4096) 8)) (Nat.pow 2 (Nat.mod (Nat.div w 32768) 8))))))) 63

/-- A code that passes the test is the code of a renaming. -/
theorem Cnt.perm_spec {w : ℕ} (h : Cnt.perm w = true) :
    ∃ f : Fin 6 → Fin 6, Function.Bijective f ∧ ∀ a, (f a : ℕ) = Cnt.val w a := by
  have h1 := Nat.eq_of_beq_eq_true h
  have hsurj : ∀ b : Fin 6, ∃ a : Fin 6, Cnt.val w a = b := by
    intro b
    have h2 : Nat.testBit 63 (b : ℕ) = true := by fin_cases b <;> rfl
    rw [← h1] at h2
    change Nat.testBit (2 ^ (w % 8) ||| (2 ^ (w / 8 % 8) ||| (2 ^ (w / 64 % 8) ||| (2 ^ (w / 512 % 8) |||
      (2 ^ (w / 4096 % 8) ||| 2 ^ (w / 32768 % 8)))))) (b : ℕ) = true at h2
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
    · exact ⟨0, by simpa [Cnt.val] using h2⟩
    · exact ⟨1, by simpa [Cnt.val] using h2⟩
    · exact ⟨2, by simpa [Cnt.val] using h2⟩
    · exact ⟨3, by simpa [Cnt.val] using h2⟩
    · exact ⟨4, by simpa [Cnt.val] using h2⟩
    · exact ⟨5, by simpa [Cnt.val] using h2⟩
  choose s hs using hsurj
  have hsi : Function.Injective s := fun b b' e => Fin.ext (by rw [← hs b, ← hs b', e])
  have hss : Function.Surjective s := Finite.injective_iff_surjective.mp hsi
  have hlt : ∀ a, Cnt.val w a < 6 := by
    intro a
    obtain ⟨b, rfl⟩ := hss a
    rw [hs b]
    exact b.isLt
  refine ⟨fun a => ⟨Cnt.val w a, hlt a⟩, Finite.surjective_iff_bijective.mp ?_, fun _ => rfl⟩
  exact fun b => ⟨s b, Fin.ext (hs b)⟩

/-- The arithmetic image is the image under the renaming. -/
theorem Cnt.imgM_eq {w : ℕ} {f : Fin 6 → Fin 6} (h : ∀ a, (f a : ℕ) = Cnt.val w a) (c : Finset (Fin 6)) :
    Cnt.imgM w (Finset.mask c) = Prof.imageMask f (Finset.mask c) := by
  have bit : ∀ (n k : ℕ), n % 2 * k = if n % 2 = 1 then k else 0 := by
    intro n k
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  rw [Prof.imageMask_eq, Fin.sum_univ_six]
  simp only [h, Cnt.val, Prof.hasBit]
  change Finset.mask c % 2 * 2 ^ (w % 8) + (Finset.mask c / 2 % 2 * 2 ^ (w / 8 % 8) +
    (Finset.mask c / 4 % 2 * 2 ^ (w / 64 % 8) + (Finset.mask c / 8 % 2 * 2 ^ (w / 512 % 8) +
    (Finset.mask c / 16 % 2 * 2 ^ (w / 4096 % 8) + Finset.mask c / 32 % 2 * 2 ^ (w / 32768 % 8))))) = _
  simp only [bit]
  norm_num
  ring

/-- The packed image of a list of masks with sizes. -/
def Cnt.packI (w : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: S => Nat.add (Nat.mul p.2 (Nat.pow 256 (Cnt.imgM w p.1))) (Cnt.packI w S)

theorem Cnt.packI_eq {w : ℕ} {f : Fin 6 → Fin 6} (h : ∀ a, (f a : ℕ) = Cnt.val w a) :
    ∀ S : List (ℕ × ℕ), (∀ p ∈ S, ∃ c : Finset (Fin 6), Finset.mask c = p.1) →
      Cnt.packI w S = Cnt.packL 256 (Cnt.image f S) := by
  intro S
  induction S with
  | nil => intro _; rfl
  | cons p S ih =>
      intro hS
      obtain ⟨c, hc⟩ := hS p (List.mem_cons_self ..)
      have e := ih fun q hq => hS q (List.mem_cons_of_mem _ hq)
      change p.2 * 256 ^ Cnt.imgM w p.1 + Cnt.packI w S =
        p.2 * 256 ^ Prof.imageMask f p.1 + Cnt.packL 256 (Cnt.image f S)
      rw [e, ← hc, Cnt.imgM_eq h]

/-- The list at a position, empty past the end. -/
def Cnt.at (R : List (List (ℕ × ℕ))) (i : ℕ) : List (ℕ × ℕ) := R.getD i []

/-- Every key of the first list is the image of a list of `R` under a renaming:
the second list gives the position and the code of the renaming. -/
def Cnt.matchAll (R : List (List (ℕ × ℕ))) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | K :: o, w :: ws =>
      Cnt.perm w.2 && (Nat.blt w.1 R.length && (Nat.beq (Cnt.packI w.2 (Cnt.at R w.1)) K && Cnt.matchAll R o ws))

/-- Matched keys are refuted. -/
theorem Cnt.matchAll_spec {m : ℕ} {R : List (List (ℕ × ℕ))} (hR : ∀ S ∈ R, Cnt.Dead m S) :
    ∀ (o : List ℕ) (ws : List (ℕ × ℕ)), Cnt.matchAll R o ws = true → ∀ K ∈ o, Cnt.Refuted m K := by
  intro o
  induction o with
  | nil => intro _ _ K hK; exact absurd hK List.not_mem_nil
  | cons K o ih =>
      intro ws h
      cases ws with
      | nil => exact absurd h (by simp [Cnt.matchAll])
      | cons w ws =>
          rw [Cnt.matchAll, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
          obtain ⟨hp, hlt, hK, hrest⟩ := h
          intro K' hK'
          rcases List.mem_cons.mp hK' with rfl | hK'
          · obtain ⟨f, hf, hv⟩ := Cnt.perm_spec hp
            have hdead := hR _ (List.getD_mem_of_lt R [] w.1 (Nat.blt_eq.mp hlt))
            rw [← Nat.eq_of_beq_eq_true hK]
            unfold Cnt.at
            rw [Cnt.packI_eq hv _ hdead.1.2.1]
            exact hdead.image hf
          · exact ih ws hrest K' hK'

/-! ### The key of a labeling -/

/-- The labels of at least three marks. -/
def Cnt.large : List (Finset (Fin 6)) :=
  let t := Prof.labs.drop 15
  let q := Prof.extend t
  let f := Prof.extend q
  t ++ q ++ f ++ Prof.extend f

def Cnt.allLabels : List (Finset (Fin 6)) :=
  (∅ :: (List.finRange 6).map fun a => ({a} : Finset (Fin 6))) ++
    ((Multi.pairs.map fun p => ({p.1, p.2} : Finset (Fin 6))) ++ Cnt.large)

theorem Cnt.allLabels_nodup : Cnt.allLabels.Nodup := by decide +kernel
theorem Cnt.mem_allLabels : ∀ c : Finset (Fin 6), c ∈ Cnt.allLabels := by decide +kernel
theorem Cnt.large_card : ∀ c ∈ Cnt.large, 3 ≤ c.card := by decide +kernel
theorem Cnt.large_nodup : Cnt.large.Nodup := by decide +kernel
theorem Cnt.mem_large : ∀ c : Finset (Fin 6), 3 ≤ c.card → c ∈ Cnt.large := by decide +kernel

/-- The labels of three marks. -/
theorem Cnt.triples_card : ∀ c ∈ Prof.labs.drop 15, c.card = 3 := by decide +kernel

theorem Cnt.triples_nodup : (Prof.labs.drop 15).Nodup := Prof.labs_nodup.sublist (List.drop_sublist _ _)

theorem Cnt.mem_triples : ∀ c : Finset (Fin 6), c.card = 3 → c ∈ Prof.labs.drop 15 := by decide +kernel

/-- The key of a labeling: the sizes of the classes of the labels of at most three marks. -/
def Cnt.key (L : Fin 34 → Finset (Fin 6)) : ℕ :=
  Cnt.packL 256 (Cnt.allLabels.map fun c => (Finset.mask c, (cls L c).card))

/-- The digits of the key are the sizes of all classes. -/
theorem Cnt.dig_key (L : Fin 34 → Finset (Fin 6)) (c : Finset (Fin 6)) :
    (cls L c).card = Cnt.dig 256 (Cnt.key L) (Finset.mask c) := by
  have hk : Cnt.keys (Cnt.allLabels.map fun c => (Finset.mask c, (cls L c).card)) = Cnt.allLabels.map Finset.mask := by
    simp [Cnt.keys]
  have hnd : (Cnt.keys (Cnt.allLabels.map fun c => (Finset.mask c, (cls L c).card))).Nodup := by
    rw [hk]
    exact Cnt.allLabels_nodup.map fun _ _ h => Finset.mask_inj h
  have hd : Cnt.digitsBelow 256 (Cnt.allLabels.map fun c => (Finset.mask c, (cls L c).card)) := by
    intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    exact Cnt.card_lt (cls L d)
  unfold Cnt.key
  exact (Cnt.dig_packL_mem 256 (by norm_num) _ hnd hd (Finset.mask c, (cls L c).card)
      (List.mem_map.mpr ⟨c, Cnt.mem_allLabels c, rfl⟩)).symm

/-- The packed blank, private groups and labels of three marks. -/
def Cnt.base (t : ℕ) (v : List ℕ) (ts : List ℕ) : ℕ :=
  t + (v.getD 0 0 * 256 + v.getD 1 0 * 256 ^ 2 + v.getD 2 0 * 256 ^ 4 + v.getD 3 0 * 256 ^ 8 +
    v.getD 4 0 * 256 ^ 16 + v.getD 5 0 * 256 ^ 32) + (ts.map fun b => 256 ^ b).sum

/-- The number of labels of a list of masks that contain a mark. -/
def Cnt.through (ts : List ℕ) (a : Fin 6) : ℕ := (ts.filter fun b => Prof.hasBit b a).length

/-- The labels of three marks of a labeling are those of the list of masks. -/
def Cnt.Triples (L : Fin 34 → Finset (Fin 6)) (ts : List ℕ) : Prop :=
  ∀ c : Finset (Fin 6), c.card = 3 → (cls L c).card = ts.count (Finset.mask c)

/-- Multiplicities of every label of at least three marks. -/
def Cnt.LargeCounts (L : Fin 34 → Finset (Fin 6)) (ts : List ℕ) : Prop :=
  ∀ c : Finset (Fin 6), 3 ≤ c.card → (cls L c).card = ts.count (Finset.mask c)

/-- The sum over a list of labels of the numbers of times that `ts` lists their masks. -/
theorem Cnt.sum_count (l : List (Finset (Fin 6))) (hnd : l.Nodup) : ∀ ts : List ℕ,
    (∀ b ∈ ts, ∃ c ∈ l, Finset.mask c = b) →
      (l.map fun c => ts.count (Finset.mask c) * 256 ^ Finset.mask c).sum = (ts.map fun b => 256 ^ b).sum := by
  have one : ∀ (l : List (Finset (Fin 6))) (c : Finset (Fin 6)), l.Nodup → c ∈ l →
      (l.map fun d => if d = c then 256 ^ Finset.mask c else 0).sum = 256 ^ Finset.mask c := by
    intro l c
    induction l with
    | nil => intro _ hm; exact absurd hm List.not_mem_nil
    | cons d l ihl =>
        intro hnd hm
        obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons]
        by_cases hdc : d = c
        · subst hdc
          have : (l.map fun e => if e = d then 256 ^ Finset.mask d else 0).sum = 0 := by
            refine List.sum_eq_zero ?_
            intro x hx
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
            exact ite_eq_right fun e' : e = d => h1 (e' ▸ he)
          rw [this, ite_eq_left rfl, add_zero]
        · rw [ite_eq_right hdc, zero_add]
          exact ihl h2 ((List.mem_cons.mp hm).resolve_left fun e => hdc e.symm)
  intro ts
  induction ts with
  | nil => intro _; simp
  | cons b ts ih =>
      intro hts
      obtain ⟨c, hc, rfl⟩ := hts b (List.mem_cons_self ..)
      have hi := ih fun b' hb' => hts b' (List.mem_cons_of_mem _ hb')
      rw [List.map_cons, List.sum_cons, ← hi, ← one l c hnd hc]
      have split : ∀ d : Finset (Fin 6), (Finset.mask c :: ts).count (Finset.mask d) * 256 ^ Finset.mask d =
          (if d = c then 256 ^ Finset.mask c else 0) + ts.count (Finset.mask d) * 256 ^ Finset.mask d := by
        intro d
        by_cases hd : d = c
        · subst hd
          simp only [List.count_cons_self, ite_true]
          ring
        · have hne : Finset.mask c ≠ Finset.mask d := fun e => hd (Finset.mask_inj e).symm
          rw [List.count_cons_of_ne hne, ite_eq_right hd, zero_add]
      simp only [split]
      clear hi ih hts split hc hnd
      induction l with
      | nil => rfl
      | cons d l ihl =>
          simp only [List.map_cons, List.sum_cons] at ihl ⊢
          omega

/-- The packed sizes of the labels of at least three marks. -/
theorem Cnt.large_pack {ts : List ℕ} (hts : ∀ b ∈ ts, ∃ c : Finset (Fin 6), 3 ≤ c.card ∧ Finset.mask c = b)
    (h : Cnt.LargeCounts L ts) :
    Cnt.packL 256 (Cnt.large.map fun c => (Finset.mask c, (cls L c).card)) =
      (ts.map fun b => 256 ^ b).sum := by
  have e : ∀ l : List (Finset (Fin 6)), (∀ c ∈ l, 3 ≤ c.card) →
      Cnt.packL 256 (l.map fun c => (Finset.mask c, (cls L c).card)) =
        (l.map fun c => ts.count (Finset.mask c) * 256 ^ Finset.mask c).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
        intro hl
        simp only [List.map_cons, Cnt.packL, List.sum_cons]
        rw [ih fun d hd => hl d (List.mem_cons_of_mem _ hd), h c (hl c (List.mem_cons_self ..))]
  rw [e _ Cnt.large_card]
  refine Cnt.sum_count _ Cnt.large_nodup ts fun b hb => ?_
  obtain ⟨c, hc, hm⟩ := hts b hb
  exact ⟨c, Cnt.mem_large c hc, hm⟩

/-- The key of a labeling is the packed blank, private groups and labels of at least three
marks, and the packed multiplicities of the pairs. -/
theorem Cnt.key_eq {t : ℕ} {v ts : List ℕ} (hb : (blank L).card = t)
    (hg : ∀ a, (group L a).card = Vec.get v a)
    (hts : ∀ b ∈ ts, ∃ c : Finset (Fin 6), 3 ≤ c.card ∧ Finset.mask c = b) (h : Cnt.LargeCounts L ts) :
    Cnt.key L = Cnt.base t v ts + Cnt.packPairs (Frozen.mult L) Multi.pairs := by
  have hp : Cnt.packPairs (fun a b => (cls L {a, b}).card) Multi.pairs =
      Cnt.packPairs (Frozen.mult L) Multi.pairs := by
    refine Cnt.packL_map_congr 256 fun p hp => ?_
    rw [Frozen.mult, ite_eq_right (Multi.pairs_ne p hp)]
  have hsplit : Cnt.packL 256 ((Multi.pairs.map fun p => ({p.1, p.2} : Finset (Fin 6))).map
      fun c => (Finset.mask c, (cls L c).card)) = Cnt.packPairs (Frozen.mult L) Multi.pairs := by
    rw [← hp, List.map_map]
    refine Cnt.packL_map_congr 256 ?_
    intro p hp
    exact Prod.ext (Finset.mask_pair (Multi.pairs_ne p hp)) rfl
  unfold Cnt.key Cnt.allLabels
  rw [List.map_append, Cnt.packL_append, List.map_append, Cnt.packL_append, hsplit, Cnt.large_pack hts h]
  have hgr : ∀ a, (cls L {a}).card = v.getD (a : ℕ) 0 := fun a => by
    rw [← Frozen.group_cls]; exact hg a
  have h0 : (cls L ∅).card = t := by rw [← Frozen.blank_cls]; exact hb
  have hl : (List.finRange 6) = [0, 1, 2, 3, 4, 5] := by decide
  have m0 : Finset.mask ∅ = 0 := by decide
  have m1 : ∀ a : Fin 6, Finset.mask {a} = 2 ^ (a : ℕ) := by decide +kernel
  rw [hl]
  simp only [List.map_cons, List.map_nil, Cnt.packL, m0, m1, hgr, h0, Cnt.base]
  norm_num
  ring

/-! ### A group of profiles -/

/-- The packed degrees of the pairs: the rows have the lengths `r`, less the private
groups and the labels of at least three marks. -/
def Cnt.degs (r v ts : List ℕ) : ℕ :=
  Cnt.packL 16 ((List.finRange 6).map fun a : Fin 6 =>
    ((a : ℕ), r.getD (a : ℕ) 0 - v.getD (a : ℕ) 0 - Cnt.through ts a))

/-- Every profile with `t` blanks, private groups of the sizes `v`, labels of
at least three marks with the masks `ts` and rows of the lengths `r` is refuted: the list
`o` holds the profiles of the enumeration. -/
def Cnt.Group (m t : ℕ) (r v ts : List ℕ) : Prop :=
  ∃ o : List ℕ, Cnt.enum (Cnt.degs r v ts) Multi.pairs 0 (Cnt.cntsOf Multi.pairs) (Cnt.base t v ts) o = true ∧
    ∀ K ∈ o, Cnt.Refuted m K

/-- An enumeration from its pieces below the multiplicities of the first pair. -/
theorem Cnt.enum_split {d : ℕ} {p : Fin 6 × Fin 6} {ps : List (Fin 6 × Fin 6)} {done : ℕ} {cs : List ℕ}
    {acc : ℕ} {o : List ℕ} (os : List (List ℕ)) (ho : os.flatten = o)
    (h : ∀ m, m ≤ Cnt.cap d done p → m < 7 →
      Cnt.enum d ps (done + m * Cnt.w p) (Cnt.tl cs) (acc + m * Cnt.v p) (os.getD m []) = true) :
    Cnt.enum d (p :: ps) done cs acc o = true := by
  have sub : ∀ m, ∀ c ∈ os.getD m [], c ∈ o := by
    intro m c hc
    rw [← ho, List.mem_flatten]
    by_cases hm : m < os.length
    · exact ⟨_, List.getD_mem_of_lt os [] m hm, hc⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
      exact absurd hc List.not_mem_nil
  rw [Cnt.enum]
  by_cases hf : Cnt.feas d done (Cnt.hd cs) = true
  · simp only [hf, ite_true]
    rw [List.foldl_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (Nat.zero_le _) (by norm_num)
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h0
      exact Cnt.enum_mono d ps _ _ _ (sub 0) h0
    · rw [List.all_eq_true]
      intro m hm
      have hm7 : m < 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      by_cases hc : m ≤ Cnt.cap d done p
      · simp only [hc, ite_true]
        exact Cnt.enum_mono d ps _ _ _ (sub m) (h m hc hm7)
      · simp only [hc, ite_false]
  · simp only [hf, Bool.false_eq_true, ite_false]

/-- A group from its enumeration and its matches. -/
theorem Cnt.Group.of {m t : ℕ} {r v ts : List ℕ} {R : List (List (ℕ × ℕ))} (hR : ∀ S ∈ R, Cnt.Dead m S)
    (d z : ℕ) (cs o : List ℕ) (ws : List (ℕ × ℕ)) (hd : Cnt.degs r v ts = d) (hz : Cnt.base t v ts = z)
    (hcs : Cnt.cntsOf Multi.pairs = cs) (he : Cnt.enum d Multi.pairs 0 cs z o = true)
    (hm : Cnt.matchAll R o ws = true) : Cnt.Group m t r v ts :=
  ⟨o, by rw [hd, hz, hcs]; exact he, Cnt.matchAll_spec hR o ws hm⟩

/-- The degree of a mark over all pairs. -/
theorem Multi.rest_pairs {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (a : Fin 6) :
    Multi.rest Multi.pairs ν a = ∑ b, ν a b := by
  unfold Multi.rest
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [ite_eq_left (Or.inl (Multi.mem_pairs hab))]
  · rw [h.loop a]; simp
  · rw [ite_eq_left (Or.inr (Multi.mem_pairs hab))]

/-- The labels of at least three marks through a mark, counted by the list of masks. -/
theorem Cnt.sum_large {ts : List ℕ} (hts : ∀ b ∈ ts, ∃ c : Finset (Fin 6), 3 ≤ c.card ∧ Finset.mask c = b)
    (h : Cnt.LargeCounts L ts) (a : Fin 6) :
    ∑ c ∈ Frozen.largeWith a, (cls L c).card = Cnt.through ts a := by
  have e : ∑ c ∈ Frozen.largeWith a, (cls L c).card =
      ∑ c ∈ Frozen.largeWith a, ts.count (Finset.mask c) :=
    Finset.sum_congr rfl fun c hc => h c (mem_filter.mp hc).2.1
  rw [e]
  clear e h
  induction ts with
  | nil => simp [Cnt.through]
  | cons b ts ih =>
      obtain ⟨d, hd, rfl⟩ := hts b (List.mem_cons_self ..)
      have hi := ih fun b' hb' => hts b' (List.mem_cons_of_mem _ hb')
      have split : ∀ c : Finset (Fin 6), (Finset.mask d :: ts).count (Finset.mask c) =
          (if c = d then 1 else 0) + ts.count (Finset.mask c) := by
        intro c
        by_cases hc : c = d
        · subst hc
          rw [List.count_cons_self, ite_eq_left rfl, add_comm]
        · rw [List.count_cons_of_ne fun e => hc (Finset.mask_inj e).symm, ite_eq_right hc, zero_add]
      simp only [split]
      rw [Finset.sum_add_distrib, hi, Finset.sum_ite_eq']
      unfold Cnt.through
      rw [List.filter_cons, Prof.hasBit_mask]
      by_cases had : a ∈ d
      · have hm : d ∈ Frozen.largeWith a := mem_filter.mpr ⟨mem_univ _, hd, had⟩
        simp only [hm, had, decide_true, ite_true, List.length_cons]
        omega
      · have hm : d ∉ Frozen.largeWith a := fun hm => had (mem_filter.mp hm).2.2
        simp only [hm, had, decide_false, ite_false, Bool.false_eq_true, zero_add]

/-- No labeling of a refuted group passes the frozen test. -/
theorem Cnt.Group.no_labeling_seven {m t : ℕ} {r v ts : List ℕ} (h : Cnt.Group m t r v ts)
    (ok : layerTest 9 6 30 118 134 X L false = true) (hm : (∑ i, (X i).card) ≤ m)
    (hb : (blank L).card = t) (hg : ∀ a, (group L a).card = Vec.get v a)
    (hr : ∀ a, (row L a).card = Vec.get r a)
    (hts : ∀ b ∈ ts, ∃ c : Finset (Fin 6), 3 ≤ c.card ∧ Finset.mask c = b) (ht : Cnt.LargeCounts L ts)
    (h7 : ∀ a : Fin 6, r.getD (a : ℕ) 0 - v.getD (a : ℕ) 0 - Cnt.through ts a ≤ 7)
    (hp : ∀ a b : Fin 6, a ≠ b → r.getD a.val 0 ≤ 6 ∨ r.getD b.val 0 ≤ 6) : False := by
  obtain ⟨o, he, ho⟩ := h
  have hdeg : ∀ a : Fin 6, Cnt.dig 16 (Cnt.degs r v ts) (a : ℕ) = ∑ b, Frozen.mult L a b := by
    intro a
    have e1 : Cnt.dig 16 (Cnt.degs r v ts) (a : ℕ) =
        r.getD (a : ℕ) 0 - v.getD (a : ℕ) 0 - Cnt.through ts a := by
      unfold Cnt.degs
      refine Cnt.dig_packL_mem 16 (by norm_num) _ ?_ ?_
        ((a : ℕ), r.getD (a : ℕ) 0 - v.getD (a : ℕ) 0 - Cnt.through ts a) ?_
      · unfold Cnt.keys
        rw [List.map_map]
        exact (List.nodup_finRange 6).map fun b c hbc => Fin.val_injective hbc
      · intro q hq
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
        exact lt_of_le_of_lt (h7 b) (by norm_num)
      · exact List.mem_map_of_mem (List.mem_finRange a)
    have e2 := Frozen.card_row_split L a
    rw [hr a, hg a, Cnt.sum_large hts ht a] at e2
    unfold Vec.get at e2
    rw [e1]
    omega
  have hmul := Frozen.mult_multi L
  have atEnd (a b : Fin 6) : Frozen.mult L a b ≤ r.getD a.val 0 := by
    have hsub := Finset.single_le_sum (f := fun b => Frozen.mult L a b)
      (fun _ _ => Nat.zero_le _) (mem_univ b)
    have e2 := Frozen.card_row_split L a
    rw [hr a] at e2
    unfold Vec.get at e2
    omega
  have hle : ∀ a b, Frozen.mult L a b ≤ 6 := by
    intro a b
    by_cases e : a = b
    · rw [e, hmul.loop]
      decide
    rcases hp a b e with ha | hb
    · exact (atEnd a b).trans ha
    · rw [hmul.symm a b]
      exact (atEnd b a).trans hb
  obtain ⟨K, hK, e⟩ := Cnt.enum_spec _ Multi.pairs 0 _ _ o (by decide) rfl he (Frozen.mult L) hle
    hmul.symm hmul.loop (fun a => by rw [Cnt.dig_zero, zero_add, Multi.rest_pairs hmul a, hdeg a])
    Multi.pairs_nodup Multi.pairs_ne Multi.pairs_mirror
    (fun a => (hdeg a).trans_le ((by
      have e2 := Frozen.card_row_split L a
      rw [hr a, hg a, Cnt.sum_large hts ht a] at e2
      unfold Vec.get at e2
      have := h7 a
      omega)))
  refine ho K hK X L ok hm ?_
  intro c
  rw [← e, ← Cnt.key_eq hb hg hts ht]
  exact Cnt.dig_key L c

/-- The case where every row has at most six entries. -/
theorem Cnt.Group.no_labeling {m t : ℕ} {r v ts : List ℕ} (h : Cnt.Group m t r v ts)
    (ok : layerTest 9 6 30 118 134 X L false = true) (hm : (∑ i, (X i).card) ≤ m)
    (h3 : ∀ x, (L x).card ≤ 3) (hb : (blank L).card = t) (hg : ∀ a, (group L a).card = Vec.get v a)
    (hr : ∀ a, (row L a).card = Vec.get r a)
    (hts : ∀ b ∈ ts, ∃ c : Finset (Fin 6), c.card = 3 ∧ Finset.mask c = b) (ht : Cnt.Triples L ts)
    (h6 : ∀ a : Fin 6, r.getD (a : ℕ) 0 ≤ 6) : False := by
  refine h.no_labeling_seven ok hm hb hg hr ?_ ?_
    (fun a => by have := h6 a; omega) (fun a _ _ => Or.inl (h6 a))
  · intro b hmem
    obtain ⟨c, hc, he⟩ := hts b hmem
    exact ⟨c, hc.ge, he⟩
  · intro c hc
    rcases hc.eq_or_lt with he | hl
    · exact ht c he.symm
    rw [Frozen.cls_big L h3 hl, card_empty, List.count_eq_zero_of_not_mem]
    intro hmem
    obtain ⟨d, hd, he⟩ := hts _ hmem
    rw [Finset.mask_inj he] at hd
    omega

/-! ### The count triples with 36 incidences -/

/-- Every profile with `t` blanks, `p` singletons and 36 incidences is refuted at 131 edges and
below, for
private groups that do not increase: without a label of three marks, or with any one such label. -/
def Cnt.Covered (t p : ℕ) : Prop :=
  ∀ v ∈ Vec.sorted p,
    (36 - p = 2 * (34 - t - p) → Cnt.Group 262 t [6, 6, 6, 6, 6, 6] v []) ∧
    (36 - p = 2 * (34 - t - p) + 1 →
      ∀ T ∈ Prof.labs.drop 15, Cnt.Group 262 t [6, 6, 6, 6, 6, 6] v [Finset.mask T])

/-- No labeling with 36 incidences and covered counts passes the frozen test with at most 131 edges. -/
theorem Cnt.Covered.no_labeling {t p : ℕ} (h : Cnt.Covered t p) (hp : p ≤ 36) (htp : t + p ≤ 34)
    (hE : 36 - p = 2 * (34 - t - p) ∨ 36 - p = 2 * (34 - t - p) + 1)
    (ok : layerTest 9 6 30 118 134 X L false = true) (hm : (∑ i, (X i).card) ≤ 262)
    (long : ∀ a, 6 ≤ (row L a).card) (hb : (blank L).card = t) (ho : (once L).card = p)
    (hs : (∑ x, (L x).card) = 36) : False := by
  have r := residual_of_layer ok
  obtain ⟨σ, v, hv, hg⟩ := Frozen.sorted_groups (fun a => (group L a).card) (of_layer r ok).private_cap
  have hsum : ∑ a, (group L a).card = p := by rw [← Frozen.private_total]; exact ho
  simp only [hsum] at hv
  -- The labeling with the renamed marks.
  have ok' : layerTest 9 6 30 118 134 X (relabel L σ.symm) false = true :=
    layerTest_relabel L false σ.symm ok
  have hb' : (blank (relabel L σ.symm)).card = t := by rw [blank_relabel]; exact hb
  have hg' : ∀ a, (group (relabel L σ.symm) a).card = Vec.get v a := fun a => by
    rw [group_relabel, Equiv.symm_symm]; exact hg a
  have hr' : ∀ a, (row (relabel L σ.symm) a).card = Vec.get [6, 6, 6, 6, 6, 6] a := fun a => by
    rw [row_relabel, Frozen.rows_six L long hs]
    fin_cases a <;> rfl
  obtain ⟨h3, hT⟩ := Frozen.label_sizes L hs (by rw [hb, ho]; omega)
  have h3' : ∀ x, (relabel L σ.symm x).card ≤ 3 := fun x => by rw [card_relabel]; exact h3 x
  have hT' : (triple (relabel L σ.symm)).card = 36 - p - 2 * (34 - t - p) := by
    have e : triple (relabel L σ.symm) = triple L := by
      ext x
      rw [mem_triple, mem_triple, card_relabel]
    rw [e, hT, hb, ho]
  have six : ∀ a : Fin 6, ([6, 6, 6, 6, 6, 6] : List ℕ).getD a.val 0 ≤ 6 := by decide
  generalize relabel L σ.symm = M at *
  rcases hE with hE | hE
  · have none : ∀ c : Finset (Fin 6), c.card = 3 → (cls M c).card = 0 := by
      intro c hc
      have h0 : triple M = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [Finset.card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hx3 : x ∈ triple M := mem_triple.mpr (by rw [mem_cls.mp hx]; exact hc)
      rw [h0] at hx3
      exact absurd hx3 (notMem_empty x)
    exact ((h v hv).1 hE).no_labeling ok' hm h3' hb' hg' hr' (by simp) (fun c hc => by simpa using none c hc) six
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (triple M).card = 1 by omega)
    have hx3 : (M x).card = 3 := mem_triple.mp (by rw [hx]; exact mem_singleton_self x)
    have only : Cnt.Triples M [Finset.mask (M x)] := by
      intro c hc
      by_cases hcx : c = M x
      · subst hcx
        rw [List.count_singleton_self]
        refine Finset.card_eq_one.mpr ⟨x, ?_⟩
        ext y
        rw [mem_cls, mem_singleton]
        constructor
        · intro hy
          have : y ∈ triple M := mem_triple.mpr (by rw [hy]; exact hx3)
          rw [hx] at this
          exact mem_singleton.mp this
        · rintro rfl
          rfl
      · rw [List.count_eq_zero_of_not_mem (by
          rw [List.mem_singleton]
          exact fun e => hcx (Finset.mask_inj e)), Finset.card_eq_zero]
        refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
        have hy3 : y ∈ triple M := mem_triple.mpr (by rw [mem_cls.mp hy]; exact hc)
        rw [hx] at hy3
        rw [mem_singleton.mp hy3] at hy
        exact hcx (mem_cls.mp hy).symm
    refine ((h v hv).2 hE _ (Cnt.mem_triples _ hx3)).no_labeling ok' hm h3' hb' hg' hr' ?_ only six
    intro b hbm
    rw [List.mem_singleton] at hbm
    exact ⟨M x, hx3, hbm.symm⟩

end Erdos151
