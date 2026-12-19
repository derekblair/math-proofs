import MathProofs.Erdos151.RamseyRename
import MathProofs.Erdos151.RamseyDoubleCover

/-! The counts (6, 20, 36) at 132 edges. With six blanks, twenty
singletons and thirty-six incidences every other label is a double, each
row has six entries, and the private groups have sizes 4, 4, 3, 3, 3 and
3. The eight doubles form a multigraph on the marks with degrees 2, 2,
3, 3, 3 and 3. After a renaming of the marks it is the multigraph of
one of the 21 configurations whose trees of cases the kernel has
checked, and after a second renaming it is the multigraph of double
labels of that configuration. The rows of the checked tree hold for the
renamed labeling, so no labeling passes the frozen test at 264 ordered
edges with these counts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {A : SimpleGraph (Fin 34)}

/-- The 21 representatives list the blank, the six singletons and their
double labels, each once. -/
theorem silentConfig_plain (i : Fin 21) : (silentConfigOf i).plain := by
  fin_cases i
  · exact silentConfig00_plain
  · exact silentConfig01_plain
  · exact silentConfig02_plain
  · exact silentConfig03_plain
  · exact silentConfig04_plain
  · exact silentConfig05_plain
  · exact silentConfig06_plain
  · exact silentConfig07_plain
  · exact silentConfig08_plain
  · exact silentConfig09_plain
  · exact silentConfig10_plain
  · exact silentConfig11_plain
  · exact silentConfig12_plain
  · exact silentConfig13_plain
  · exact silentConfig14_plain
  · exact silentConfig15_plain
  · exact silentConfig16_plain
  · exact silentConfig17_plain
  · exact silentConfig18_plain
  · exact silentConfig19_plain
  · exact silentConfig20_plain

/-- The labels of a representative are distinct. -/
theorem silentConfig_inj (i : Fin 21) : Function.Injective (silentConfigOf i).lab := by
  fin_cases i
  · exact silentConfig00_inj
  · exact silentConfig01_inj
  · exact silentConfig02_inj
  · exact silentConfig03_inj
  · exact silentConfig04_inj
  · exact silentConfig05_inj
  · exact silentConfig06_inj
  · exact silentConfig07_inj
  · exact silentConfig08_inj
  · exact silentConfig09_inj
  · exact silentConfig10_inj
  · exact silentConfig11_inj
  · exact silentConfig12_inj
  · exact silentConfig13_inj
  · exact silentConfig14_inj
  · exact silentConfig15_inj
  · exact silentConfig16_inj
  · exact silentConfig17_inj
  · exact silentConfig18_inj
  · exact silentConfig19_inj
  · exact silentConfig20_inj

/-- At six blanks and twenty singletons, thirty-six incidences leave
eight doubles and no larger label. -/
theorem Frozen.six_labels (six : (blank L).card = 6) (p : (once L).card = 20)
    (tot : (∑ x, (L x).card) = 36) :
    (twice L).card = 8 ∧ ∀ i, (L i).card ≤ 2 := by
  have lo := double_count L
  have t := sum_le_sum (s := univ) fun x _ =>
    (show (if x ∈ blank L then 1 else 0) + (if x ∈ once L then 1 else 0) +
      (if x ∈ twice L then 1 else 0) ≤ 1 by
      simp only [blank,mem_once,twice,mem_filter,mem_univ,true_and]; split_ifs <;> omega)
  simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at t
  refine ⟨by omega,?_⟩
  intro i
  by_contra! big
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      2 ≤ (L x).card + (if x ∈ blank L then 2 else 0) + if x ∈ once L then 1 else 0 := by
    simp only [blank,mem_once,mem_filter,mem_univ,true_and]; split_ifs <;> omega
  have u := sum_lt_sum each ⟨i,mem_univ _,by omega⟩
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at u
  omega

/-- The multigraph of the doubles of a labeling. -/
def Frozen.mult (L : Fin 34 → Finset (Fin 6)) (a b : Fin 6) : ℕ :=
  if a = b then 0 else (cls L {a, b}).card

theorem Frozen.mult_symm (L : Fin 34 → Finset (Fin 6)) (a b : Fin 6) :
    Frozen.mult L a b = Frozen.mult L b a := by
  unfold Frozen.mult
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Finset.pair_comm]

theorem Frozen.mult_diag (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) : Frozen.mult L a a = 0 := by
  simp [Frozen.mult]

theorem Frozen.mult_multi (L : Fin 34 → Finset (Fin 6)) : Multi (Frozen.mult L) :=
  ⟨mult_symm L, mult_diag L⟩

theorem image_pair (σ : Fin 6 ≃ Fin 6) (a b : Fin 6) :
    ({a, b} : Finset (Fin 6)).image σ = {σ a, σ b} := by
  simp

/-- The classes of the doubles at a mark. -/
theorem Frozen.card_doubles (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :
    ((univ.erase a).biUnion fun b => cls L {a, b}).card = ∑ b, Frozen.mult L a b := by
  rw [card_biUnion]
  · rw [← Finset.sum_erase_add univ (fun b => Frozen.mult L a b) (mem_univ a)]
    have e : ∀ b ∈ univ.erase a, (cls L {a, b}).card = Frozen.mult L a b := by
      intro b hb
      rw [Frozen.mult, ite_eq_right (Ne.symm (mem_erase.mp hb).1)]
    rw [sum_congr rfl e, Frozen.mult_diag, add_zero]
  · intro b hba b' hb' hne
    refine cls_disjoint (fun e => hne ?_)
    have hmem : b ∈ ({a, b} : Finset (Fin 6)) := Finset.mem_insert_of_mem (mem_singleton_self b)
    rw [e] at hmem
    rcases mem_insert.mp hmem with e' | e'
    · exact absurd e' (mem_erase.mp hba).1
    · exact mem_singleton.mp e'

/-- The row of a mark is its private group and its doubles. -/
theorem Frozen.row_split (L : Fin 34 → Finset (Fin 6)) (h2 : ∀ x, (L x).card ≤ 2) (a : Fin 6) :
    row L a = group L a ∪ (univ.erase a).biUnion fun b => cls L {a, b} := by
  apply subset_antisymm
  · intro x hx
    have hxa : a ∈ L x := (mem_filter.mp hx).2
    rw [Finset.mem_union]
    by_cases h0 : (L x).card = 0
    · have : L x = ∅ := card_eq_zero.mp h0
      rw [this] at hxa
      exact absurd hxa (by simp)
    · by_cases h1 : (L x).card = 1
      · obtain ⟨c, hc⟩ := card_eq_one.mp h1
        rw [hc] at hxa
        have : c = a := (mem_singleton.mp hxa).symm
        exact Or.inl (mem_filter.mpr ⟨mem_univ _, by rw [hc, this]⟩)
      · have hle := h2 x
        obtain ⟨b, c, hbc, hcard⟩ := card_eq_two.mp (show (L x).card = 2 by omega)
        rw [hcard] at hxa
        refine Or.inr ?_
        rw [Finset.mem_biUnion]
        by_cases hab : a = b
        · subst hab
          exact ⟨c, mem_erase.mpr ⟨Ne.symm hbc, mem_univ _⟩, mem_cls.mpr hcard⟩
        · have hac : a = c := by
            rcases mem_insert.mp hxa with e | e
            · exact absurd e hab
            · exact mem_singleton.mp e
          subst hac
          exact ⟨b, mem_erase.mpr ⟨hbc, mem_univ _⟩, mem_cls.mpr (hcard.trans (Finset.pair_comm b a))⟩
  · intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hx).2]; exact mem_singleton_self a⟩
    · obtain ⟨b, _, hx⟩ := mem_biUnion.mp hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [mem_cls.mp hx]; exact mem_insert_self a {b}⟩

/-- The size of the row of a mark. -/
theorem Frozen.card_row (L : Fin 34 → Finset (Fin 6)) (h2 : ∀ x, (L x).card ≤ 2) (a : Fin 6) :
    (row L a).card = (group L a).card + ∑ b, Frozen.mult L a b := by
  rw [row_split L h2 a, card_union_of_disjoint]
  · rw [card_doubles]
  · apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨b, hb', hx'⟩ := mem_biUnion.mp hb
    have h1 : L x = {a} := (mem_filter.mp hx).2
    have h2' : L x = {a, b} := mem_cls.mp hx'
    have hmem : b ∈ ({a} : Finset (Fin 6)) := by
      rw [← h1, h2']
      exact Finset.mem_insert_of_mem (mem_singleton_self b)
    exact (mem_erase.mp hb').1 (mem_singleton.mp hmem)

/-- The degree of a mark in the multigraph of the doubles. -/
theorem Frozen.deg_mult (L : Fin 34 → Finset (Fin 6)) (h2 : ∀ x, (L x).card ≤ 2) (a : Fin 6) :
    ∑ b, Frozen.mult L a b = (row L a).card - (group L a).card := by
  rw [card_row L h2 a]
  omega

/-- Exactly two rows have four private vertices, and the others three. -/
theorem Frozen.SixTwenty.two_fours (S : SixTwenty A L) :
    ∃ u v : Fin 6, u ≠ v ∧ (group L u).card = 4 ∧ (group L v).card = 4 ∧
      ∀ w, w ≠ u → w ≠ v → (group L w).card = 3 := by
  have size (a : Fin 6) : (group L a).card = 3 + if (group L a).card = 4 then 1 else 0 := by
    by_cases hf : (group L a).card = 4
    · rw [ite_eq_left hf]
      omega
    · rw [ite_eq_right hf]
      have := S.toRows.private_cap a
      have := S.groups a
      omega
  have e2 : ∑ a, (if (group L a).card = 4 then 1 else 0) =
      (univ.filter fun a => (group L a).card = 4).card := by
    rw [Finset.sum_boole]
    rfl
  have e : ∑ a, (group L a).card = 18 + (univ.filter fun a => (group L a).card = 4).card := by
    rw [sum_congr rfl (fun a _ => size a), sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, e2]
  have hc : (univ.filter fun a => (group L a).card = 4).card = 2 := by
    rw [← private_total, S.count] at e
    omega
  obtain ⟨u, v, huv, hfour⟩ := card_eq_two.mp hc
  have mu : u ∈ univ.filter fun a => (group L a).card = 4 := by
    rw [hfour]
    exact mem_insert_self u {v}
  have mv : v ∈ univ.filter fun a => (group L a).card = 4 := by
    rw [hfour]
    exact mem_insert_of_mem (mem_singleton_self v)
  refine ⟨u, v, huv, (mem_filter.mp mu).2, (mem_filter.mp mv).2, fun w hwu hwv => ?_⟩
  have hf : (group L w).card ≠ 4 := by
    intro hf
    have hmw : w ∈ univ.filter fun a => (group L a).card = 4 := mem_filter.mpr ⟨mem_univ _, hf⟩
    rw [hfour] at hmw
    rcases mem_insert.mp hmw with e | e
    · exact hwu e
    · exact hwv (mem_singleton.mp e)
  rw [size w, ite_eq_right hf]

/-- No labeling passes the frozen test at 264 ordered edges with six
blanks, twenty singletons and thirty-six incidences. -/
theorem Frozen.silent_six (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (inv : PartnerInventory L (∑ i, (X i).card))
    (six : (blank L).card = 6) (p : (once L).card = 20) (s : (∑ x, (L x).card) = 36)
    (m : mass r.graph univ = 264) : False := by
  have h := of_layer r ok
  have c := covers_blanks ok
  have seen : SeesRows r.graph L := fun x i hi => by
    obtain ⟨y, hy, hx⟩ := (conditions ok).2.2.2.1 x i hi
    exact ⟨y, mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, hy⟩⟩
  have long (i) : 6 ≤ (row L i).card := (inv.1.1.1.1.1 i).1
  have S : SixTwenty r.graph L := SixTwenty.mk h c six p long s
  have h2 : ∀ x, (L x).card ≤ 2 := (six_labels six p s).2
  obtain ⟨u, v, huv, hu, hv, hrest⟩ := S.two_fours
  obtain ⟨τ, hτu, hτv⟩ := relabel_four u v huv
  -- The groups of four move to the marks 0 and 1.
  have g₁ : ∀ a : Fin 6, (group (relabel L τ) a).card = if a = 0 ∨ a = 1 then 4 else 3 := by
    intro a
    rw [group_relabel L τ]
    by_cases ha : a = 0 ∨ a = 1
    · rw [ite_eq_left ha]
      rcases ha with rfl | rfl
      · rw [show τ.symm 0 = u from by rw [← hτu]; exact τ.symm_apply_apply u]
        exact hu
      · rw [show τ.symm 1 = v from by rw [← hτv]; exact τ.symm_apply_apply v]
        exact hv
    · rw [ite_eq_right ha]
      have hu' : τ.symm a ≠ u := fun e => ha (Or.inl (by rw [← τ.apply_symm_apply a, e, hτu]))
      have hv' : τ.symm a ≠ v := fun e => ha (Or.inr (by rw [← τ.apply_symm_apply a, e, hτv]))
      exact hrest _ hu' hv'
  have h2₁ : ∀ x, ((relabel L τ) x).card ≤ 2 := fun x => by rw [card_relabel]; exact h2 x
  -- The multigraph of the doubles has the degrees 2, 2, 3, 3, 3 and 3.
  have νdeg : ∀ a, ∑ b, Frozen.mult (relabel L τ) a b = ![2, 2, 3, 3, 3, 3] a := by
    intro a
    have e1 := deg_mult L h2 (τ.symm a)
    rw [S.length, ← group_relabel L τ a, g₁ a] at e1
    have e2 : ∀ b, Frozen.mult (relabel L τ) a b = Frozen.mult L (τ.symm a) (τ.symm b) := by
      intro b
      by_cases hab : a = b
      · subst hab
        simp [Frozen.mult]
      · rw [Frozen.mult, ite_eq_right hab, cls_relabel L τ, image_pair, Frozen.mult,
          ite_eq_right (fun e => hab (τ.symm.injective e))]
    rw [sum_congr rfl (fun b _ => e2 b),
      show (∑ b, Frozen.mult L (τ.symm a) (τ.symm b)) = ∑ b, Frozen.mult L (τ.symm a) b from
        Equiv.sum_comp τ.symm _,
      e1]
    fin_cases a <;> simp
  obtain ⟨f, i, hgood, hcov⟩ := Multi.covered_all (Multi.mem_all (mult_multi _) νdeg)
  have hf : Function.Bijective f := hgood.2
  obtain ⟨σ, hs⟩ : ∃ σ : Fin 6 ≃ Fin 6, ⇑σ.symm = f :=
    ⟨(Equiv.ofBijective f hf).symm, rfl⟩
  -- The renamed multigraph is the multigraph of double labels of the representative.
  have hm : ∀ a b, Frozen.mult (relabel (relabel L τ) σ) a b = Config.mult (silentConfigOf i) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [Frozen.mult, Config.mult]
    · have hcv := hcov a b
      rw [Frozen.mult, ite_eq_right (fun e => hab (hf.injective e)), Config.mult,
        ite_eq_right hab] at hcv
      rw [Frozen.mult, ite_eq_right hab, cls_relabel (relabel L τ) σ, image_pair, hs, Config.mult,
        ite_eq_right hab]
      exact hcv
  have six₂ : (blank (relabel (relabel L τ) σ)).card = 6 := by
    rw [blank_relabel, blank_relabel]
    exact six
  have key : ∀ a : Fin 6, (f a = 0 ∨ f a = 1) ↔ (a = 0 ∨ a = 1) := by
    intro a
    rcases hgood.1 with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · constructor
      · rintro (h0 | h1)
        · exact Or.inl (hf.injective (h0.trans e0.symm))
        · exact Or.inr (hf.injective (h1.trans e1.symm))
      · rintro (rfl | rfl)
        · exact Or.inl e0
        · exact Or.inr e1
    · constructor
      · rintro (h0 | h1)
        · exact Or.inr (hf.injective (h0.trans e1.symm))
        · exact Or.inl (hf.injective (h1.trans e0.symm))
      · rintro (rfl | rfl)
        · exact Or.inr e0
        · exact Or.inl e1
  have gc : ∀ a : Fin 6,
      (group (relabel (relabel L τ) σ) a).card = if a = 0 ∨ a = 1 then 4 else 3 := by
    intro a
    rw [group_relabel (relabel L τ) σ, hs, g₁]
    simp only [key a]
  have plain := silentConfig_plain i
  have ctx : Ctx r.graph (relabel (relabel L τ) σ) (silentConfigOf i) := by
    refine ⟨Rows_relabel σ (Rows_relabel τ h), covers_relabel σ (covers_relabel τ c),
      sees_relabel σ (sees_relabel τ seen), ?_, silentConfig_inj i, ?_, m⟩
    · intro x
      by_cases h0 : ((relabel (relabel L τ) σ) x).card = 0
      · have e : (relabel (relabel L τ) σ) x = ∅ := card_eq_zero.mp h0
        obtain ⟨k, hk⟩ := (silentConfigOf i).mem_labels plain.2.2.1
        exact mem_image.mpr ⟨k, mem_univ _, hk.trans e.symm⟩
      · by_cases h1 : ((relabel (relabel L τ) σ) x).card = 1
        · obtain ⟨a, ha⟩ := card_eq_one.mp h1
          obtain ⟨k, hk⟩ := (silentConfigOf i).mem_labels (plain.2.2.2.1 a)
          exact mem_image.mpr ⟨k, mem_univ _, hk.trans ha.symm⟩
        · have hle : ((relabel (relabel L τ) σ) x).card ≤ 2 := by
            rw [card_relabel, card_relabel]
            exact h2 x
          obtain ⟨a, b, hab, ha⟩ := card_eq_two.mp (show ((relabel (relabel L τ) σ) x).card = 2 by omega)
          have hpos : 0 < (cls (relabel (relabel L τ) σ) {a, b}).card :=
            card_pos.mpr ⟨x, mem_cls.mpr ha⟩
          have hmem : {a, b} ∈ (silentConfigOf i).doubles := by
            have e : 0 < Config.mult (silentConfigOf i) a b := by
              rw [← hm a b, Frozen.mult, ite_eq_right hab]
              exact hpos
            rw [Config.mult, ite_eq_right hab] at e
            obtain ⟨c, hc⟩ := List.length_pos_iff_exists_mem.mp e
            have ec : c = {a, b} := of_decide_eq_true (List.mem_filter.mp hc).2
            rw [← ec]
            exact (List.mem_filter.mp hc).1
          obtain ⟨k, hk⟩ := (silentConfigOf i).mem_labels ((plain.2.2.2.2 {a, b} hmem).2)
          exact mem_image.mpr ⟨k, mem_univ _, hk.trans ha.symm⟩
    · intro k
      rcases plain.2.1 _ ((silentConfigOf i).lab_mem k) with hE | hsing | hdoub
      · unfold Config.size
        rw [hE, ← blank_cls, six₂]
        rfl
      · obtain ⟨a, ha⟩ := hsing
        unfold Config.size
        rw [ha, ← group_cls, gc a]
        simp
      · obtain ⟨hcard, hlab⟩ := plain.2.2.2.2 _ hdoub
        obtain ⟨a, b, hab, ha⟩ := card_eq_two.mp hcard
        have hcv := hm a b
        rw [Config.mult, ite_eq_right hab, Frozen.mult, ite_eq_right hab] at hcv
        unfold Config.size
        rw [ha, hcv]
        have hc2 : ({a, b} : Finset (Fin 6)).card = 2 := card_eq_two.mpr ⟨a, b, hab, rfl⟩
        simp [hc2]
  obtain ⟨t, hw, hl⟩ := silentTrees_checked i
  exact Tree.sound ctx (layerTest_relabel _ false σ (layerTest_relabel L false τ ok)) r rfl t [] hw hl
    (by intro r' hr'; simp at hr')

/-- The last field without the excluded case: the test at `hi` edges
apart from 264 ordered edges with the counts (6, 20, 36). -/
def PartnerTestOpen (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ∀ r : ResidualGraph lo hi X, ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → (∀ x, (X x).card = 7) ∧
      ∀ v, Sharp26 r.graph (dual r.graph univ v)) →
    ∀ L : Fin 34 → Finset (Fin 6), PartnerInventory L (∑ i, (X i).card) →
      ((∑ i, (X i).card) ≠ 264 ∨ (blank L).card ≠ 6 ∨ (once L).card ≠ 20 ∨
        (∑ x, (L x).card) ≠ 36) →
      layerTest 9 6 30 118 134 X L false = false

/-- The excluded case closes the last field at 132 edges. -/
theorem PartnerTestOpen.test (t : PartnerTestOpen 132 132) : PartnerTest34 132 132 := by
  intro X r out reg L inv
  by_cases h : layerTest 9 6 30 118 134 X L false = false
  · exact h
  · exfalso
    have ok : layerTest 9 6 30 118 134 X L false = true := by
      cases hh : layerTest 9 6 30 118 134 X L false with
      | true => rfl
      | false => exact absurd hh h
    have hm : (∑ i, (X i).card) = 264 := by
      by_contra hn
      exact h (t X r out reg L inv (Or.inl hn))
    have r' : ResidualGraph 118 134 X :=
      ⟨r.loopless, r.edge, le_trans (by norm_num) r.lower, r.upper.trans (by norm_num), r.cap⟩
    have m : mass r.graph univ = 264 := by
      rw [r.mass_eq]
      exact hm
    have six : (blank L).card = 6 := by
      by_contra hn
      exact h (t X r out reg L inv (Or.inr (Or.inl hn)))
    have p : (once L).card = 20 := by
      by_contra hn
      exact h (t X r out reg L inv (Or.inr (Or.inr (Or.inl hn))))
    have s : (∑ x, (L x).card) = 36 := by
      by_contra hn
      exact h (t X r out reg L inv (Or.inr (Or.inr (Or.inr hn))))
    exact Frozen.silent_six ok r' inv six p s m

/-- The four fields after the exclusion of the counts (6, 20, 36) at 132 edges. -/
structure SilentTests34 : Prop where
  short : OrientedShort34
  sparse : PartnerTest34 119 130
  first : PartnerTest34 131 131
  second : PartnerTestOpen 132 132

theorem SilentTests34.partners (t : SilentTests34) : PartnerTests34 :=
  ⟨t.short, t.sparse, t.first, PartnerTestOpen.test t.second⟩

theorem bound_from_silent {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : SilentTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_partners G hk n h t.partners

end Erdos151
