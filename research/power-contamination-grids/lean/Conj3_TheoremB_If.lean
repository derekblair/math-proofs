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





/-!
General lower bound for power contamination on grids (Mehiri–Nadji rules (a)–(h)):
every contaminating set of the `n × m` grid has at least `(n+m+2)/4` cells.
Stability lemma (unions of boxes at pairwise Chebyshev distance ≥ 3 are closed) + box merging.
-/

noncomputable section
open Classical

namespace PCBox

def Threat (C : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  (1 ≤ i ∧ 1 ≤ j ∧ C (i-1) (j-1) ∧ C (i+1) (j+1)) ∨   -- (a)
  (1 ≤ i ∧ 1 ≤ j ∧ C (i+1) (j-1) ∧ C (i-1) (j+1)) ∨   -- (b)
  (1 ≤ i ∧ C (i-1) j ∧ C (i+1) j) ∨                   -- (c)
  (1 ≤ j ∧ C i (j-1) ∧ C i (j+1)) ∨                   -- (d)
  (1 ≤ i ∧ 1 ≤ j ∧ C i (j-1) ∧ C (i-1) j) ∨           -- (e)
  (1 ≤ j ∧ C i (j-1) ∧ C (i+1) j) ∨                   -- (f)
  (C (i+1) j ∧ C i (j+1)) ∨                           -- (g)
  (1 ≤ i ∧ C (i-1) j ∧ C i (j+1))                     -- (h)

/-- `C` is closed under contamination inside the `n × m` grid. -/
def Closed (n m : ℕ) (C : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, i < n → j < m → Threat C i j → C i j

def InS {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < m), ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)) ∈ S

/-- The final contaminated set of Algorithm 1: the least closed set containing `S`. -/
def Contam {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Prop, (∀ a b, InS S a b → C a b) → Closed n m C → C i j

def Contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ p : Fin n × Fin m, Contam S p.1 p.2

theorem Threat_mono {C D : ℕ → ℕ → Prop} (hCD : ∀ a b, C a b → D a b) {i j : ℕ}
    (h : Threat C i j) : Threat D i j := by
  unfold Threat at *
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h3, h4⟩ | ⟨h1, h3, h4⟩
  · exact Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCD _ _ h3, hCD _ _ h4⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))))))

theorem contam_closed {n m : ℕ} (S : Finset (Fin n × Fin m)) : Closed n m (Contam S) := by
  intro i j hi hj hT C hS hC
  exact hC i j hi hj (Threat_mono (fun a b h => h C hS hC) hT)

theorem InS_contam {n m : ℕ} (S : Finset (Fin n × Fin m)) {a b : ℕ} (h : InS S a b) :
    Contam S a b := fun _ hS _ => hS a b h

theorem InS_bound {n m : ℕ} {S : Finset (Fin n × Fin m)} {a b : ℕ} (h : InS S a b) :
    a < n ∧ b < m := by
  obtain ⟨ha, hb, -⟩ := h; exact ⟨ha, hb⟩

/-- axis-parallel box `[r1,r2] × [c1,c2]` -/
structure Box where
  r1 : ℕ
  r2 : ℕ
  c1 : ℕ
  c2 : ℕ
deriving DecidableEq

def Box.wf (B : Box) : Prop := B.r1 ≤ B.r2 ∧ B.c1 ≤ B.c2
def Box.mem (B : Box) (i j : ℕ) : Prop := B.r1 ≤ i ∧ i ≤ B.r2 ∧ B.c1 ≤ j ∧ j ≤ B.c2
/-- weight = height + width + 2 -/
def Box.wt (B : Box) : ℕ := (B.r2 + 1 - B.r1) + (B.c2 + 1 - B.c1) + 2
/-- Chebyshev distance at least 3 -/
def far (B B' : Box) : Prop :=
  B.r2 + 3 ≤ B'.r1 ∨ B'.r2 + 3 ≤ B.r1 ∨ B.c2 + 3 ≤ B'.c1 ∨ B'.c2 + 3 ≤ B.c1
def merge (B B' : Box) : Box := ⟨min B.r1 B'.r1, max B.r2 B'.r2, min B.c1 B'.c1, max B.c2 B'.c2⟩

def U (bs : List Box) (i j : ℕ) : Prop := ∃ B ∈ bs, B.mem i j

theorem merge_wt {B B' : Box} (h : B.wf) (h' : B'.wf) (hn : ¬ far B B') :
    (merge B B').wt ≤ B.wt + B'.wt := by
  unfold far at hn; unfold Box.wf at h h'
  simp only [Box.wt, merge]
  omega

/-- **Stability lemma.** -/
theorem stable (n m : ℕ) (bs : List Box) (hsep : ∀ B ∈ bs, ∀ B' ∈ bs, B = B' ∨ far B B') :
    Closed n m (U bs) := by
  intro i j _ _ hT
  have key : ∀ (p1 q1 p2 q2 : ℕ),
      (∀ B : Box, B.mem p1 q1 → B.mem p2 q2 → B.mem i j) →
      (∀ B B' : Box, B.mem p1 q1 → B'.mem p2 q2 → far B B' → False) →
      U bs p1 q1 → U bs p2 q2 → U bs i j := by
    intro p1 q1 p2 q2 hsame hfar ⟨B, hB, h1⟩ ⟨B', hB', h2⟩
    rcases hsep B hB B' hB' with rfl | hf
    · exact ⟨B, hB, hsame B h1 h2⟩
    · exact (hfar B B' h1 h2 hf).elim
  rcases hT with ⟨a1, a2, h1, h2⟩ | ⟨a1, a2, h1, h2⟩ | ⟨a1, h1, h2⟩ | ⟨a1, h1, h2⟩ |
    ⟨a1, a2, h1, h2⟩ | ⟨a1, h1, h2⟩ | ⟨h1, h2⟩ | ⟨a1, h1, h2⟩ <;>
  refine key _ _ _ _ ?_ ?_ h1 h2 <;>
  · intro B B'
    try intro B''
    simp only [Box.mem, far] at *
    omega

def wsum (bs : List Box) : ℕ := (bs.map Box.wt).sum

theorem wsum_perm {bs cs : List Box} (h : bs.Perm cs) : wsum bs = wsum cs :=
  (h.map _).sum_eq


/-! ## Theorem B (⇐): block filling -/

-- rule helpers
theorem rule_d {C : ℕ → ℕ → Prop} {i j : ℕ} (hj : 1 ≤ j) (h1 : C i (j-1)) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h1, h2⟩)))
theorem rule_e {C : ℕ → ℕ → Prop} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h1 : C i (j-1))
    (h2 : C (i-1) j) : Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hj, h1, h2⟩))))
theorem rule_f {C : ℕ → ℕ → Prop} {i j : ℕ} (hj : 1 ≤ j) (h1 : C i (j-1)) (h2 : C (i+1) j) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h1, h2⟩)))))
theorem rule_g {C : ℕ → ℕ → Prop} {i j : ℕ} (h1 : C (i+1) j) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
theorem rule_h {C : ℕ → ℕ → Prop} {i j : ℕ} (hi : 1 ≤ i) (h1 : C (i-1) j) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, h1, h2⟩))))))


section fill
variable {n m : ℕ} {C : ℕ → ℕ → Prop}

def Full (C : ℕ → ℕ → Prop) (r0 r1 c0 c1 : ℕ) : Prop := ∀ i j, r0 ≤ i → i ≤ r1 → c0 ≤ j → j ≤ c1 → C i j

/-- ⊕-fill: `A = [r0,r1]×[c0,c1]` and `B = [r1+2,r2]×[c1+2,c2]` full ⇒ bounding box full. -/
theorem fill_pl (hC : Closed n m C) {r0 r1 r2 c0 c1 c2 : ℕ} (hr : r2 < n) (hc : c2 < m)
    (h01 : r0 ≤ r1) (h12 : r1 + 2 ≤ r2) (g01 : c0 ≤ c1) (g12 : c1 + 2 ≤ c2)
    (hA : Full C r0 r1 c0 c1) (hB : Full C (r1+2) r2 (c1+2) c2) : Full C r0 r2 c0 c2 := by
  have K : ∀ i j, i < n → j < m → Threat C i j → C i j := hC
  -- centre
  have cen : C (r1+1) (c1+1) := K _ _ (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by simpa using hA r1 c1 h01 le_rfl g01 le_rfl,
      by simpa using hB (r1+2) (c1+2) le_rfl h12 le_rfl g12⟩)
  -- row r1+1 rightwards
  have rowR : ∀ d, c1 + 1 + d ≤ c2 → C (r1+1) (c1+1+d) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      exact K _ _ (by omega) (by omega) (rule_f (by omega) (by simpa using ih (by omega))
        (hB _ _ (by omega) h12 (by omega) (by omega)))
  -- row r1+1 leftwards
  have rowL : ∀ d, d ≤ c1 + 1 - c0 → C (r1+1) (c1+1-d) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      have e : c1 + 1 - (d+1) + 1 = c1 + 1 - d := by omega
      exact K _ _ (by omega) (by omega) (rule_h (by omega) (by simpa using hA r1 _ h01 le_rfl (by omega) (by omega))
        (by rw [e]; exact ih (by omega)))
  -- column c1+1 downwards
  have colD : ∀ d, r1 + 1 + d ≤ r2 → C (r1+1+d) (c1+1) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      exact K _ _ (by omega) (by omega) (rule_h (by omega) (by simpa using ih (by omega))
        (hB _ _ (by omega) (by omega) le_rfl g12))
  -- column c1+1 upwards
  have colU : ∀ d, d ≤ r1 + 1 - r0 → C (r1+1-d) (c1+1) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      have e : r1 + 1 - (d+1) + 1 = r1 + 1 - d := by omega
      exact K _ _ (by omega) (by omega) (rule_f (by omega) (by simpa using hA _ c1 (by omega) (by omega) g01 le_rfl)
        (by rw [e]; exact ih (by omega)))
  have row : ∀ j, c0 ≤ j → j ≤ c2 → C (r1+1) j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j (c1+1) with h | h
    · have := rowL (c1 + 1 - j) (by omega); rwa [show c1 + 1 - (c1 + 1 - j) = j by omega] at this
    · have := rowR (j - (c1+1)) (by omega); rwa [show c1 + 1 + (j - (c1 + 1)) = j by omega] at this
  have col : ∀ i, r0 ≤ i → i ≤ r2 → C i (c1+1) := by
    intro i h1 h2
    rcases Nat.lt_or_ge i (r1+1) with h | h
    · have := colU (r1 + 1 - i) (by omega); rwa [show r1 + 1 - (r1 + 1 - i) = i by omega] at this
    · have := colD (i - (r1+1)) (by omega); rwa [show r1 + 1 + (i - (r1 + 1)) = i by omega] at this
  -- top-right quadrant rows r0..r1, cols c1+2..c2 : rule (f) from left and below
  have TR : ∀ s, ∀ a b, a + b = s → a ≤ r1 - r0 → c1 + 2 + b ≤ c2 → C (r1 - a) (c1 + 2 + b) := by
    intro s; induction s with
    | zero =>
      intro a b hab ha hb
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact K _ _ (by omega) (by omega) (rule_f (by omega) (by simpa using col r1 h01 (by omega))
        (by simpa [show r1 - 0 + 1 = r1 + 1 by omega] using row (c1+2) (by omega) g12))
    | succ s ih =>
      intro a b hab ha hb
      have left : C (r1 - a) (c1 + 2 + b - 1) := by
        rcases b with _ | b
        · simpa using col (r1 - a) (by omega) (by omega)
        · have := ih a b (by omega) ha (by omega); simpa [show c1 + 2 + (b+1) - 1 = c1 + 2 + b by omega] using this
      have below : C (r1 - a + 1) (c1 + 2 + b) := by
        rcases a with _ | a
        · simpa using row (c1 + 2 + b) (by omega) hb
        · have := ih a b (by omega) (by omega) hb
          rwa [show r1 - (a+1) + 1 = r1 - a by omega]
      exact K _ _ (by omega) (by omega) (rule_f (by omega) left below)
  -- bottom-left quadrant rows r1+2..r2, cols c0..c1 : rule (h) from above and right
  have BL : ∀ s, ∀ a b, a + b = s → r1 + 2 + a ≤ r2 → b ≤ c1 - c0 → C (r1 + 2 + a) (c1 - b) := by
    intro s; induction s with
    | zero =>
      intro a b hab ha hb
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact K _ _ (by omega) (by omega) (rule_h (by omega) (by simpa using row c1 g01 (by omega))
        (by simpa using col (r1+2) (by omega) h12))
    | succ s ih =>
      intro a b hab ha hb
      have above : C (r1 + 2 + a - 1) (c1 - b) := by
        rcases a with _ | a
        · simpa using row (c1 - b) (by omega) (by omega)
        · have := ih a b (by omega) (by omega) hb; simpa [show r1 + 2 + (a+1) - 1 = r1 + 2 + a by omega] using this
      have right : C (r1 + 2 + a) (c1 - b + 1) := by
        rcases b with _ | b
        · simpa using col (r1 + 2 + a) (by omega) ha
        · have := ih a b (by omega) ha (by omega)
          rwa [show c1 - (b+1) + 1 = c1 - b by omega]
      exact K _ _ (by omega) (by omega) (rule_h (by omega) above right)
  intro i j hi1 hi2 hj1 hj2
  by_cases hi : i ≤ r1
  · by_cases hj : j ≤ c1
    · exact hA i j hi1 hi hj1 hj
    · by_cases hj' : j = c1 + 1
      · subst hj'; exact col i hi1 hi2
      · have := TR ((r1 - i) + (j - (c1+2))) (r1 - i) (j - (c1+2)) rfl (by omega) (by omega)
        rwa [show r1 - (r1 - i) = i by omega, show c1 + 2 + (j - (c1 + 2)) = j by omega] at this
  · by_cases hi' : i = r1 + 1
    · subst hi'; exact row j hj1 hj2
    · by_cases hj : c1 + 2 ≤ j
      · exact hB i j (by omega) hi2 hj hj2
      · by_cases hj' : j = c1 + 1
        · subst hj'; exact col i hi1 hi2
        · have := BL ((i - (r1+2)) + (c1 - j)) (i - (r1+2)) (c1 - j) rfl (by omega) (by omega)
          rwa [show r1 + 2 + (i - (r1 + 2)) = i by omega, show c1 - (c1 - j) = j by omega] at this


/-- ⊖-fill: `X = [r0,r1]×[c1+2,c2]` and `Y = [r1+2,r2]×[c0,c1]` full ⇒ bounding box full. -/
theorem fill_mi (hC : Closed n m C) {r0 r1 r2 c0 c1 c2 : ℕ} (hr : r2 < n) (hc : c2 < m)
    (h01 : r0 ≤ r1) (h12 : r1 + 2 ≤ r2) (g01 : c0 ≤ c1) (g12 : c1 + 2 ≤ c2)
    (hX : Full C r0 r1 (c1+2) c2) (hY : Full C (r1+2) r2 c0 c1) : Full C r0 r2 c0 c2 := by
  have K : ∀ i j, i < n → j < m → Threat C i j → C i j := hC
  have cen : C (r1+1) (c1+1) := K _ _ (by omega) (by omega)
    (Or.inr (Or.inl ⟨by omega, by omega, by simpa using hY (r1+2) c1 le_rfl h12 g01 le_rfl,
      by simpa using hX r1 (c1+2) h01 le_rfl le_rfl g12⟩))
  have rowR : ∀ d, c1 + 1 + d ≤ c2 → C (r1+1) (c1+1+d) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      exact K _ _ (by omega) (by omega) (rule_e (by omega) (by omega) (by simpa using ih (by omega))
        (by simpa using hX r1 _ h01 le_rfl (by omega) (by omega)))
  have rowL : ∀ d, d ≤ c1 + 1 - c0 → C (r1+1) (c1+1-d) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      have e : c1 + 1 - (d+1) + 1 = c1 + 1 - d := by omega
      exact K _ _ (by omega) (by omega) (rule_g (hY _ _ le_rfl h12 (by omega) (by omega))
        (by rw [e]; exact ih (by omega)))
  have colD : ∀ d, r1 + 1 + d ≤ r2 → C (r1+1+d) (c1+1) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      exact K _ _ (by omega) (by omega) (rule_e (by omega) (by omega)
        (by simpa using hY _ c1 (by omega) (by omega) g01 le_rfl) (by simpa using ih (by omega)))
  have colU : ∀ d, d ≤ r1 + 1 - r0 → C (r1+1-d) (c1+1) := by
    intro d; induction d with
    | zero => intro _; simpa using cen
    | succ d ih =>
      intro h
      have e : r1 + 1 - (d+1) + 1 = r1 + 1 - d := by omega
      exact K _ _ (by omega) (by omega) (rule_g (by rw [e]; exact ih (by omega))
        (hX _ _ (by omega) (by omega) le_rfl g12))
  have row : ∀ j, c0 ≤ j → j ≤ c2 → C (r1+1) j := by
    intro j h1 h2
    rcases Nat.lt_or_ge j (c1+1) with h | h
    · have := rowL (c1 + 1 - j) (by omega); rwa [show c1 + 1 - (c1 + 1 - j) = j by omega] at this
    · have := rowR (j - (c1+1)) (by omega); rwa [show c1 + 1 + (j - (c1 + 1)) = j by omega] at this
  have col : ∀ i, r0 ≤ i → i ≤ r2 → C i (c1+1) := by
    intro i h1 h2
    rcases Nat.lt_or_ge i (r1+1) with h | h
    · have := colU (r1 + 1 - i) (by omega); rwa [show r1 + 1 - (r1 + 1 - i) = i by omega] at this
    · have := colD (i - (r1+1)) (by omega); rwa [show r1 + 1 + (i - (r1 + 1)) = i by omega] at this
  -- top-left quadrant: rule (g) from below and right
  have TL : ∀ s, ∀ a b, a + b = s → a ≤ r1 - r0 → b ≤ c1 - c0 → C (r1 - a) (c1 - b) := by
    intro s; induction s with
    | zero =>
      intro a b hab ha hb
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact K _ _ (by omega) (by omega) (rule_g (by simpa using row c1 g01 (by omega))
        (by simpa using col r1 h01 (by omega)))
    | succ s ih =>
      intro a b hab ha hb
      have below : C (r1 - a + 1) (c1 - b) := by
        rcases a with _ | a
        · simpa using row (c1 - b) (by omega) (by omega)
        · have := ih a b (by omega) (by omega) hb
          rwa [show r1 - (a+1) + 1 = r1 - a by omega]
      have right : C (r1 - a) (c1 - b + 1) := by
        rcases b with _ | b
        · simpa using col (r1 - a) (by omega) (by omega)
        · have := ih a b (by omega) ha (by omega)
          rwa [show c1 - (b+1) + 1 = c1 - b by omega]
      exact K _ _ (by omega) (by omega) (rule_g below right)
  -- bottom-right quadrant: rule (e) from left and above
  have BR : ∀ s, ∀ a b, a + b = s → r1 + 2 + a ≤ r2 → c1 + 2 + b ≤ c2 → C (r1 + 2 + a) (c1 + 2 + b) := by
    intro s; induction s with
    | zero =>
      intro a b hab ha hb
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact K _ _ (by omega) (by omega) (rule_e (by omega) (by omega)
        (by simpa using col (r1+2) (by omega) h12) (by simpa using row (c1+2) (by omega) g12))
    | succ s ih =>
      intro a b hab ha hb
      have left : C (r1 + 2 + a) (c1 + 2 + b - 1) := by
        rcases b with _ | b
        · simpa using col (r1 + 2 + a) (by omega) ha
        · have := ih a b (by omega) ha (by omega)
          simpa [show c1 + 2 + (b+1) - 1 = c1 + 2 + b by omega] using this
      have above : C (r1 + 2 + a - 1) (c1 + 2 + b) := by
        rcases a with _ | a
        · simpa using row (c1 + 2 + b) (by omega) hb
        · have := ih a b (by omega) (by omega) hb
          simpa [show r1 + 2 + (a+1) - 1 = r1 + 2 + a by omega] using this
      exact K _ _ (by omega) (by omega) (rule_e (by omega) (by omega) left above)
  intro i j hi1 hi2 hj1 hj2
  by_cases hi : i ≤ r1
  · by_cases hj : c1 + 2 ≤ j
    · exact hX i j hi1 hi hj hj2
    · by_cases hj' : j = c1 + 1
      · subst hj'; exact col i hi1 hi2
      · have := TL ((r1 - i) + (c1 - j)) (r1 - i) (c1 - j) rfl (by omega) (by omega)
        rwa [show r1 - (r1 - i) = i by omega, show c1 - (c1 - j) = j by omega] at this
  · by_cases hi' : i = r1 + 1
    · subst hi'; exact row j hj1 hj2
    · by_cases hj : j ≤ c1
      · exact hY i j (by omega) hi2 hj1 hj
      · by_cases hj' : j = c1 + 1
        · subst hj'; exact col i hi1 hi2
        · have := BR ((i - (r1+2)) + (j - (c1+2))) (i - (r1+2)) (j - (c1+2)) rfl (by omega) (by omega)
          rwa [show r1 + 2 + (i - (r1 + 2)) = i by omega, show c1 + 2 + (j - (c1 + 2)) = j by omega] at this


end fill


open SepPerm in
/-- **Theorem B (⇐)**: the closure of the (spaced) configuration of a separable permutation
contains its whole bounding box. -/
theorem sep_fill {n m : ℕ} {C : ℕ → ℕ → Prop} (hC : Closed n m C) : ∀ {L : List ℕ}, IsSep L →
    ∀ r0 c0, r0 + 2 * (L.length - 1) < n → c0 + 2 * (L.length - 1) < m →
    (∀ t v, L[t]? = some v → C (r0 + 2 * v) (c0 + 2 * t)) →
    Full C r0 (r0 + 2 * (L.length - 1)) c0 (c0 + 2 * (L.length - 1)) := by
  intro L hL
  induction hL with
  | one =>
    intro r0 c0 _ _ hP i j h1 h2 h3 h4
    have := hP 0 0 rfl
    simp at h2 h4 this
    rw [show i = r0 by omega, show j = c0 by omega]; exact this
  | @pl a b ha hb iha ihb =>
    intro r0 c0 hr hc hP
    have pa := List.length_pos_iff.mpr (sep_ne_nil ha)
    have pb := List.length_pos_iff.mpr (sep_ne_nil hb)
    rw [pl_length] at hr hc ⊢
    have hA := iha r0 c0 (by omega) (by omega) (by
      intro t v htv
      have ht : t < a.length := by
        by_contra h; push Not at h; rw [List.getElem?_eq_none h] at htv; cases htv
      have := hP t v (by rw [pl, List.getElem?_append_left ht]; exact htv)
      exact this)
    have hB := ihb (r0 + 2 * a.length) (c0 + 2 * a.length) (by omega) (by omega) (by
      intro t v htv
      have := hP (a.length + t) (v + a.length) (by
        rw [pl, List.getElem?_append_right (by omega), List.getElem?_map]
        simp [htv])
      rw [show r0 + 2 * a.length + 2 * v = r0 + 2 * (v + a.length) by ring,
        show c0 + 2 * a.length + 2 * t = c0 + 2 * (a.length + t) by ring]
      exact this)
    have := fill_pl (C := C) hC (r0 := r0) (r1 := r0 + 2 * (a.length - 1))
      (r2 := r0 + 2 * (a.length + b.length - 1)) (c0 := c0) (c1 := c0 + 2 * (a.length - 1))
      (c2 := c0 + 2 * (a.length + b.length - 1)) hr hc (by omega) (by omega) (by omega) (by omega) hA
      (by
        intro i j h1 h2 h3 h4
        exact hB i j (by omega) (by omega) (by omega) (by omega))
    exact this
  | @mi a b ha hb iha ihb =>
    intro r0 c0 hr hc hP
    have pa := List.length_pos_iff.mpr (sep_ne_nil ha)
    have pb := List.length_pos_iff.mpr (sep_ne_nil hb)
    rw [mi_length] at hr hc ⊢
    have hA := iha (r0 + 2 * b.length) c0 (by omega) (by omega) (by
      intro t v htv
      have ht : t < a.length := by
        by_contra h; push Not at h; rw [List.getElem?_eq_none h] at htv; cases htv
      have := hP t (v + b.length) (by
        rw [mi, List.getElem?_append_left (by simpa using ht), List.getElem?_map]; simp [htv])
      rw [show r0 + 2 * b.length + 2 * v = r0 + 2 * (v + b.length) by ring]
      exact this)
    have hB := ihb r0 (c0 + 2 * a.length) (by omega) (by omega) (by
      intro t v htv
      have := hP (a.length + t) v (by
        rw [mi, List.getElem?_append_right (by simp)]
        simpa using htv)
      rw [show c0 + 2 * a.length + 2 * t = c0 + 2 * (a.length + t) by ring]
      exact this)
    have := fill_mi (C := C) hC (r0 := r0) (r1 := r0 + 2 * (b.length - 1))
      (r2 := r0 + 2 * (a.length + b.length - 1)) (c0 := c0) (c1 := c0 + 2 * (a.length - 1))
      (c2 := c0 + 2 * (a.length + b.length - 1)) hr hc (by omega) (by omega) (by omega) (by omega)
      (by intro i j h1 h2 h3 h4; exact hB i j (by omega) (by omega) (by omega) (by omega))
      (by intro i j h1 h2 h3 h4; exact hA i j (by omega) (by omega) (by omega) (by omega))
    exact this

open SepPerm in
/-- **Theorem B (⇐) on the odd square**: if `S` contains the configuration `{(2·L[t], 2t)}` of a
separable permutation `L` of length `k+1`, then `S` contaminates `G(2k+1, 2k+1)`. -/
theorem thmB_if (k : ℕ) (L : List ℕ) (hL : IsSep L) (hlen : L.length = k + 1)
    (S : Finset (Fin (2*k+1) × Fin (2*k+1)))
    (hS : ∀ t v, L[t]? = some v → InS S (2 * v) (2 * t)) : Contaminating S := by
  rintro ⟨i, j⟩ C hSC hC
  have := sep_fill hC hL 0 0 (by omega) (by omega) (by
    intro t v htv; simpa using hSC _ _ (hS t v htv))
  exact this i j (by omega) (by omega) (by omega) (by omega)

end PCBox

#print axioms SepPerm.card_SepF
#print axioms PCBox.thmB_if
