import Mathlib

/-!
Separable permutations (one-line notation as lists over `ℕ`) and their count by the large
Schröder numbers. Self-contained piece of the Conjecture 3 formalization (arXiv:2509.12756).
-/

noncomputable section
open Classical

namespace SepPerm

/-- direct sum `a ⊕ b` -/
def pl (a b : List ℕ) : List ℕ := a ++ b.map (· + a.length)
/-- skew sum `a ⊖ b` -/
def mi (a b : List ℕ) : List ℕ := a.map (· + b.length) ++ b

inductive IsSep : List ℕ → Prop
  | one : IsSep [0]
  | pl {a b : List ℕ} : IsSep a → IsSep b → IsSep (pl a b)
  | mi {a b : List ℕ} : IsSep a → IsSep b → IsSep (mi a b)

theorem pl_length (a b : List ℕ) : (pl a b).length = a.length + b.length := by simp [pl]
theorem mi_length (a b : List ℕ) : (mi a b).length = a.length + b.length := by simp [mi]

theorem perm_pl {a b : List ℕ} (ha : a.Perm (List.range a.length)) (hb : b.Perm (List.range b.length)) :
    (pl a b).Perm (List.range (pl a b).length) := by
  rw [pl_length, List.range_add, pl]
  refine List.Perm.append ha ?_
  have := hb.map (· + a.length)
  refine this.trans ?_
  rw [List.map_congr_left (fun x _ => Nat.add_comm x a.length)]

theorem perm_mi {a b : List ℕ} (ha : a.Perm (List.range a.length)) (hb : b.Perm (List.range b.length)) :
    (mi a b).Perm (List.range (mi a b).length) := by
  rw [mi_length, Nat.add_comm, List.range_add, mi]
  refine (List.perm_append_comm).trans ?_
  refine List.Perm.append hb ?_
  have := ha.map (· + b.length)
  refine this.trans ?_
  rw [List.map_congr_left (fun x _ => Nat.add_comm x b.length)]

theorem sep_perm {L : List ℕ} (h : IsSep L) : L.Perm (List.range L.length) := by
  induction h with
  | one => simp
  | pl _ _ iha ihb => exact perm_pl iha ihb
  | mi _ _ iha ihb => exact perm_mi iha ihb

theorem sep_ne_nil {L : List ℕ} (h : IsSep L) : L ≠ [] := by
  induction h with
  | one => simp
  | pl _ _ iha _ => simp [pl, iha]
  | mi _ _ iha _ => simp [mi, iha]

theorem lt_of_perm {L : List ℕ} (h : L.Perm (List.range L.length)) {x : ℕ} (hx : x ∈ L) :
    x < L.length := by
  have := h.subset hx; simpa using this

theorem mem_of_perm {L : List ℕ} (h : L.Perm (List.range L.length)) {x : ℕ} (hx : x < L.length) :
    x ∈ L := h.symm.subset (by simpa using hx)

/-- weakly ⊕-decomposable: a proper nonempty prefix uses exactly the smallest values. -/
def wdec (L : List ℕ) : Prop := ∃ k, 0 < k ∧ k < L.length ∧ ∀ x ∈ L.take k, x < k

theorem wdec_pl {a b : List ℕ} (ha : a.Perm (List.range a.length)) (ha0 : a ≠ []) (hb0 : b ≠ []) :
    wdec (pl a b) := by
  refine ⟨a.length, List.length_pos_iff.mpr ha0, ?_, ?_⟩
  · rw [pl_length]; have := List.length_pos_iff.mpr hb0; omega
  · intro x hx
    rw [pl, List.take_left' rfl] at hx
    exact lt_of_perm ha hx

/-- `k` distinct naturals all `< k - 1`... pigeonhole helper -/
theorem exists_ge_of_nodup {l : List ℕ} (hl : l.Nodup) {k : ℕ} (hk : l.length = k) (hk0 : 0 < k) (c : ℕ) (hc : 0 < c) :
    ∃ x ∈ l, k ≤ x + c := by
  by_contra h
  push Not at h
  have hsub : l.toFinset ⊆ Finset.range (k - c) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := h x hx
    simp; omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hl, Finset.card_range] at this
  omega

theorem not_wdec_mi {a b : List ℕ} (ha : a.Perm (List.range a.length))
    (hb : b.Perm (List.range b.length)) (ha00 : a ≠ []) (hb0 : b ≠ []) : ¬ wdec (mi a b) := by
  rintro ⟨k, hk0, hkl, hk⟩
  rw [mi_length] at hkl
  have hbpos := List.length_pos_iff.mpr hb0
  by_cases hka : k ≤ a.length
  · -- prefix lies inside `a.map (+|b|)`
    have htake : (mi a b).take k = (a.take k).map (· + b.length) := by
      rw [mi, List.take_append_of_le_length (by simpa using hka), List.map_take]
    have hnd : (a.take k).Nodup := (ha.nodup_iff.mpr (List.nodup_range)).sublist (List.take_sublist _ _)
    obtain ⟨x, hx, hge⟩ := exists_ge_of_nodup hnd (by simp; omega) hk0 b.length hbpos
    have := hk (x + b.length) (by rw [htake]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
    omega
  · -- prefix contains the value `|a| - 1 + |b|`
    push Not at hka
    have ha0 : 0 < a.length := List.length_pos_iff.mpr ha00
    have hmem : a.length - 1 ∈ a := mem_of_perm ha (by omega)
    have : a.length - 1 + b.length ∈ (mi a b).take k := by
      rw [mi, List.take_append]
      apply List.mem_append_left
      rw [List.take_of_length_le (by simp; omega)]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
    have := hk _ this
    omega

theorem split_sep {L : List ℕ} (h : IsSep L) : ∀ k, 0 < k → k < L.length →
    (∀ x ∈ L.take k, x < k) → IsSep (L.take k) ∧ IsSep ((L.drop k).map (· - k)) := by
  induction h with
  | one => intro k hk0 hk1; simp at hk1; omega
  | @pl a b ha hb iha ihb =>
    intro k hk0 hkl hk
    rw [pl_length] at hkl
    rcases lt_trichotomy k a.length with hlt | heq | hgt
    · have ht : (pl a b).take k = a.take k := by
        rw [pl, List.take_append_of_le_length hlt.le]
      have hd : (pl a b).drop k = a.drop k ++ b.map (· + a.length) := by
        rw [pl, List.drop_append_of_le_length hlt.le]
      rw [ht] at hk ⊢
      obtain ⟨A1, A2⟩ := iha k hk0 hlt hk
      refine ⟨A1, ?_⟩
      rw [hd, List.map_append, List.map_map]
      have e : (b.map ((· - k) ∘ (· + a.length))) = b.map (· + ((a.drop k).map (· - k)).length) := by
        apply List.map_congr_left
        intro y _
        simp only [Function.comp, List.length_map, List.length_drop]
        omega
      rw [e]
      exact IsSep.pl A2 hb
    · subst heq
      have ht : (pl a b).take a.length = a := by rw [pl, List.take_left' rfl]
      have hd : (pl a b).drop a.length = b.map (· + a.length) := by rw [pl, List.drop_left' rfl]
      rw [ht, hd, List.map_map]
      refine ⟨ha, ?_⟩
      have e : b.map ((· - a.length) ∘ (· + a.length)) = b := by
        conv_rhs => rw [← List.map_id b]
        apply List.map_congr_left; intro y _; simp
      rw [e]; exact hb
    · set k' := k - a.length with hk'
      have ht : (pl a b).take k = pl a (b.take k') := by
        rw [pl, List.take_append, List.take_of_length_le hgt.le, pl, List.map_take]
      have hd : (pl a b).drop k = (b.drop k').map (· + a.length) := by
        rw [pl, List.drop_append, List.drop_of_length_le hgt.le, List.nil_append, List.map_drop]
      have hkb : ∀ x ∈ b.take k', x < k' := by
        intro x hx
        have : x + a.length ∈ (pl a b).take k := by
          rw [ht, pl]; apply List.mem_append_right
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        have := hk _ this
        omega
      obtain ⟨B1, B2⟩ := ihb k' (by omega) (by omega) hkb
      rw [ht, hd, List.map_map]
      refine ⟨IsSep.pl ha B1, ?_⟩
      have e : (b.drop k').map ((· - k) ∘ (· + a.length)) = (b.drop k').map (· - k') := by
        apply List.map_congr_left; intro y _; simp only [Function.comp]; omega
      rw [e]; exact B2
  | @mi a b ha hb _ _ =>
    intro k hk0 hkl hk
    exact absurd ⟨k, hk0, hkl, hk⟩ (not_wdec_mi (sep_perm ha) (sep_perm hb) (sep_ne_nil ha) (sep_ne_nil hb))

/-- complement (value reversal) -/
def comp (L : List ℕ) : List ℕ := L.map (fun x => L.length - 1 - x)

theorem comp_length (L : List ℕ) : (comp L).length = L.length := by simp [comp]

theorem comp_pl {a b : List ℕ} (ha : a.Perm (List.range a.length)) (hb : b.Perm (List.range b.length)) :
    comp (pl a b) = mi (comp a) (comp b) := by
  simp only [comp, pl, mi, List.length_append, List.map_append, List.map_map, List.length_map]
  congr 1
  · apply List.map_congr_left; intro x hx
    have := lt_of_perm ha hx
    simp only [Function.comp]; omega
  · apply List.map_congr_left; intro y hy
    have := lt_of_perm hb hy
    simp only [Function.comp]; omega

theorem comp_mi {a b : List ℕ} (ha : a.Perm (List.range a.length)) (hb : b.Perm (List.range b.length)) :
    comp (mi a b) = pl (comp a) (comp b) := by
  simp only [comp, pl, mi, List.length_append, List.map_append, List.map_map, List.length_map]
  congr 1
  · apply List.map_congr_left; intro x hx
    have := lt_of_perm ha hx
    simp only [Function.comp]; omega
  · apply List.map_congr_left; intro y hy
    have := lt_of_perm hb hy
    simp only [Function.comp]; omega

theorem comp_sep {L : List ℕ} (h : IsSep L) : IsSep (comp L) := by
  induction h with
  | one => simpa [comp] using IsSep.one
  | @pl a b ha hb iha ihb => rw [comp_pl (sep_perm ha) (sep_perm hb)]; exact IsSep.mi iha ihb
  | @mi a b ha hb iha ihb => rw [comp_mi (sep_perm ha) (sep_perm hb)]; exact IsSep.pl iha ihb

theorem comp_comp {L : List ℕ} (h : L.Perm (List.range L.length)) : comp (comp L) = L := by
  rw [comp, comp_length, comp, List.map_map]
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left; intro x hx
  have := lt_of_perm h hx
  simp only [Function.comp, id]; omega

/-- For a separable list of length ≥ 2: exactly one of `L`, `comp L` is weakly ⊕-decomposable. -/
theorem wdec_comp {L : List ℕ} (h : IsSep L) (h2 : 2 ≤ L.length) : wdec L ↔ ¬ wdec (comp L) := by
  cases h with
  | one => simp at h2
  | @pl a b ha hb =>
    rw [comp_pl (sep_perm ha) (sep_perm hb)]
    have n1 := not_wdec_mi (sep_perm (comp_sep ha)) (sep_perm (comp_sep hb))
      (by have := sep_ne_nil ha; simpa [comp] using this) (by have := sep_ne_nil hb; simpa [comp] using this)
    exact ⟨fun _ => n1, fun _ => wdec_pl (sep_perm ha) (sep_ne_nil ha) (sep_ne_nil hb)⟩
  | @mi a b ha hb =>
    rw [comp_mi (sep_perm ha) (sep_perm hb)]
    have n1 := not_wdec_mi (sep_perm ha) (sep_perm hb) (sep_ne_nil ha) (sep_ne_nil hb)
    have w := wdec_pl (a := comp a) (b := comp b) (sep_perm (comp_sep ha)) (by have := sep_ne_nil ha; simpa [comp] using this)
      (by have := sep_ne_nil hb; simpa [comp] using this)
    exact ⟨fun h => absurd h n1, fun h => absurd w h⟩

/-! ## Counting -/

open Finset

def SepF (n : ℕ) : Finset (List ℕ) := ((List.range n).permutations.toFinset).filter IsSep

theorem mem_SepF {n : ℕ} {L : List ℕ} : L ∈ SepF n ↔ IsSep L ∧ L.length = n := by
  simp only [SepF, mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hs⟩; exact ⟨hs, by simpa using hp.length_eq⟩
  · rintro ⟨hs, rfl⟩; exact ⟨sep_perm hs, hs⟩

def D (n : ℕ) : Finset (List ℕ) := (SepF n).filter wdec
def I (n : ℕ) : Finset (List ℕ) := (SepF n).filter (fun L => ¬ wdec L)

theorem card_split (n : ℕ) : (SepF n).card = (D n).card + (I n).card :=
  (Finset.card_filter_add_card_filter_not _).symm

theorem card_I_eq_D {n : ℕ} (hn : 2 ≤ n) : (I n).card = (D n).card := by
  apply Finset.card_nbij' comp comp
  · intro L hL
    simp only [I, D, coe_filter, Set.mem_setOf_eq, mem_SepF] at hL ⊢
    obtain ⟨⟨hs, hl⟩, hw⟩ := hL
    refine ⟨⟨comp_sep hs, by rw [comp_length, hl]⟩, ?_⟩
    have := wdec_comp hs (by omega)
    by_contra hc; exact hw (this.mpr hc)
  · intro L hL
    simp only [I, D, coe_filter, Set.mem_setOf_eq, mem_SepF] at hL ⊢
    obtain ⟨⟨hs, hl⟩, hw⟩ := hL
    exact ⟨⟨comp_sep hs, by rw [comp_length, hl]⟩, (wdec_comp hs (by omega)).mp hw⟩
  · intro L hL
    simp only [I, coe_filter, Set.mem_setOf_eq, mem_SepF] at hL
    exact comp_comp (sep_perm hL.1.1)
  · intro L hL
    simp only [D, coe_filter, Set.mem_setOf_eq, mem_SepF] at hL
    exact comp_comp (sep_perm hL.1.1)

theorem SepF_one : SepF 1 = {[0]} := by
  ext L
  rw [mem_SepF, mem_singleton]
  constructor
  · rintro ⟨hs, hl⟩
    have hp := sep_perm hs
    rw [hl] at hp
    simpa using hp
  · rintro rfl; exact ⟨IsSep.one, rfl⟩

theorem D_one : D 1 = ∅ := by
  ext L; simp only [D, mem_filter, SepF_one, mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, k, h0, h1, -⟩; simp at h1; omega

theorem I_one : I 1 = {[0]} := by
  ext L; simp only [I, mem_filter, SepF_one, mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; refine ⟨rfl, ?_⟩; rintro ⟨k, h0, h1, -⟩; simp at h1; omega

theorem SepF_zero : SepF 0 = ∅ := by
  ext L; rw [mem_SepF]; simp only [Finset.notMem_empty, iff_false, not_and]
  intro hs hl; exact sep_ne_nil hs (List.eq_nil_of_length_eq_zero hl)

theorem drop_ge {L : List ℕ} (hp : L.Perm (List.range L.length)) {k : ℕ} (hk : k ≤ L.length)
    (hlt : ∀ x ∈ L.take k, x < k) : ∀ z ∈ L.drop k, k ≤ z := by
  intro z hz
  by_contra hzk
  push Not at hzk
  have hnd : L.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hndt : (L.take k).Nodup := hnd.sublist (List.take_sublist _ _)
  have hsub : (L.take k).toFinset ⊆ Finset.range k := by
    intro x hx; rw [List.mem_toFinset] at hx; simpa using hlt x hx
  have hcard : (Finset.range k).card ≤ (L.take k).toFinset.card := by
    rw [List.toFinset_card_of_nodup hndt, Finset.card_range, List.length_take]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hzt : z ∈ L.take k := by
    rw [← List.mem_toFinset, heq]; simpa using hzk
  have h2 : (L.take k ++ L.drop k).Nodup := by rw [List.take_append_drop]; exact hnd
  rw [List.nodup_append] at h2
  exact h2.2.2 z hzt z hz rfl

theorem pl_take_drop {L : List ℕ} (hp : L.Perm (List.range L.length)) {k : ℕ} (hk : k ≤ L.length)
    (hlt : ∀ x ∈ L.take k, x < k) : pl (L.take k) ((L.drop k).map (· - k)) = L := by
  have hge := drop_ge hp hk hlt
  rw [pl, List.map_map, List.length_take, Nat.min_eq_left hk]
  conv_rhs => rw [← List.take_append_drop k L]
  congr 1
  conv_rhs => rw [← List.map_id (L.drop k)]
  apply List.map_congr_left; intro z hz
  have := hge z hz
  simp only [Function.comp, id]; omega

theorem pl_inj {a b a' b' : List ℕ} (hl : a.length = a'.length) (h : pl a b = pl a' b') :
    a = a' ∧ b = b' := by
  unfold pl at h
  have h1 := congrArg (List.take a.length) h
  have h2 := congrArg (List.drop a.length) h
  rw [List.take_left' rfl, hl, List.take_left' rfl] at h1
  rw [List.drop_left' rfl, hl, List.drop_left' rfl] at h2
  refine ⟨h1, ?_⟩
  exact (List.map_injective_iff.mpr (add_left_injective a'.length)) h2

theorem D_eq (m : ℕ) : D (m+1) =
    (range m).biUnion (fun j => (I (j+1) ×ˢ SepF (m - j)).image (fun p => pl p.1 p.2)) := by
  ext L
  simp only [mem_biUnion, mem_range, mem_image, mem_product, Prod.exists]
  constructor
  · intro hL
    simp only [D, mem_filter, mem_SepF] at hL
    obtain ⟨⟨hs, hl⟩, hw⟩ := hL
    let k := Nat.find hw
    have hk : 0 < k ∧ k < L.length ∧ ∀ x ∈ L.take k, x < k := Nat.find_spec hw
    obtain ⟨hk0, hkl, hkp⟩ := hk
    obtain ⟨A, B⟩ := split_sep hs k hk0 hkl hkp
    refine ⟨k - 1, by omega, L.take k, (L.drop k).map (· - k), ⟨?_, ?_⟩, ?_⟩
    · simp only [I, mem_filter, mem_SepF, List.length_take]
      refine ⟨⟨A, by omega⟩, ?_⟩
      rintro ⟨k', h0', h1', h2'⟩
      rw [List.length_take] at h1'
      have hmin := Nat.find_min hw (show k' < k by omega)
      apply hmin
      refine ⟨h0', by omega, ?_⟩
      rw [List.take_take, Nat.min_eq_left (by omega)] at h2'
      exact h2'
    · rw [mem_SepF]; refine ⟨B, ?_⟩; simp; omega
    · exact pl_take_drop (sep_perm hs) hkl.le hkp
  · rintro ⟨j, hj, a, b, ⟨ha, hb⟩, rfl⟩
    simp only [I, mem_filter, mem_SepF] at ha
    rw [mem_SepF] at hb
    simp only [D, mem_filter, mem_SepF]
    refine ⟨⟨IsSep.pl ha.1.1 hb.1, by rw [pl_length, ha.1.2, hb.2]; omega⟩, ?_⟩
    exact wdec_pl (sep_perm ha.1.1) (sep_ne_nil ha.1.1) (sep_ne_nil hb.1)

theorem card_D (m : ℕ) : (D (m+1)).card = ∑ j ∈ range m, (I (j+1)).card * (SepF (m - j)).card := by
  rw [D_eq, card_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [card_image_of_injOn, card_product]
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, Set.mem_prod, mem_coe, I, mem_filter, mem_SepF] at hab hab'
    have := pl_inj (by rw [hab.1.1.2, hab'.1.1.2]) h
    exact Prod.ext this.1 this.2
  · intro j _ j' _ hne
    rw [Function.onFun, disjoint_left]
    intro L hL hL'
    simp only [mem_image, mem_product, Prod.exists] at hL hL'
    obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hL
    obtain ⟨a', b', ⟨ha', hb'⟩, h⟩ := hL'
    simp only [I, mem_filter, mem_SepF] at ha ha'
    -- WLOG compare lengths j+1 and j'+1
    have key : ∀ (x y x' y' : List ℕ), x.length < x'.length → x ≠ [] →
        x.Perm (List.range x.length) → pl x' y' = pl x y → ¬ wdec x' → (x'.length < (pl x' y').length) → False := by
      intro x y x' y' hlt hx0 hxp heq hnw hlen
      apply hnw
      refine ⟨x.length, List.length_pos_iff.mpr hx0, hlt, ?_⟩
      intro z hz
      have : x'.take x.length = x := by
        have e := congrArg (List.take x.length) heq
        rw [pl, List.take_append_of_le_length hlt.le, pl, List.take_left' rfl] at e
        exact e
      rw [this] at hz
      exact lt_of_perm hxp hz
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b a' b' (by rw [ha.1.2, ha'.1.2]; omega) (sep_ne_nil ha.1.1) (sep_perm ha.1.1) h ha'.2
        (by rw [pl_length]; have := sep_ne_nil (mem_SepF.mp hb').1; have := List.length_pos_iff.mpr this; omega)
    · exact key a' b' a b (by rw [ha.1.2, ha'.1.2]; omega) (sep_ne_nil ha'.1.1) (sep_perm ha'.1.1) h.symm ha.2
        (by rw [pl_length]; have := sep_ne_nil (mem_SepF.mp hb).1; have := List.length_pos_iff.mpr this; omega)

/-- Large Schröder numbers (OEIS A006318), by the standard recurrence
`r 0 = 1`, `r (n+1) = r n + ∑_{k=0}^{n} r k * r (n-k)`. -/
def schroeder : ℕ → ℕ
  | 0 => 1
  | n+1 => schroeder n + ∑ k : Fin (n+1), schroeder k.val * schroeder (n - k.val)
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals have := k.isLt
  all_goals omega

theorem schroeder_zero : schroeder 0 = 1 := by rw [schroeder]

theorem schroeder_succ (n : ℕ) :
    schroeder (n+1) = schroeder n + ∑ k ∈ range (n+1), schroeder k * schroeder (n - k) := by
  rw [schroeder, Fin.sum_univ_eq_sum_range (fun k => schroeder k * schroeder (n - k))]

theorem card_SepF_two {n : ℕ} (hn : 2 ≤ n) : (SepF n).card = 2 * (D n).card := by
  rw [card_split, card_I_eq_D hn]; ring

theorem card_I_succ_succ (j : ℕ) : (I (j+2)).card = (D (j+2)).card := card_I_eq_D (by omega)

/-- **Separable permutations of length `n+1` are counted by the large Schröder number `r_n`.** -/
theorem card_SepF (n : ℕ) : (SepF (n+1)).card = schroeder n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [SepF_one, schroeder_zero]; rfl
    · have h2 : (SepF (m+2)).card = 2 * (D (m+2)).card := card_SepF_two (by omega)
      rw [h2, card_D (m+1), sum_range_succ', schroeder_succ, sum_range_succ']
      simp only [Nat.sub_zero, zero_add, I_one, card_singleton, one_mul, schroeder_zero]
      rw [ih m (by omega)]
      have hs : ∀ j ∈ range m, 2 * ((I (j+1+1)).card * (SepF (m + 1 - (j+1))).card)
          = schroeder (j+1) * schroeder (m - (j+1)) := by
        intro j hj
        rw [mem_range] at hj
        rw [card_I_succ_succ, ← mul_assoc, ← card_SepF_two (by omega)]
        rw [show j + 1 + 1 = (j+1) + 1 by rfl, ih (j+1) (by omega)]
        rw [show m + 1 - (j+1) = (m - (j+1)) + 1 by omega, ih (m - (j+1)) (by omega)]
      rw [mul_add, mul_sum, sum_congr rfl hs]
      ring

theorem schroeder_values : schroeder 1 = 2 ∧ schroeder 2 = 6 ∧ schroeder 3 = 22 ∧ schroeder 4 = 90 := by
  simp [schroeder_succ, schroeder_zero, Finset.sum_range_succ]

end SepPerm

#print axioms SepPerm.card_SepF



