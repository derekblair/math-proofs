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

/-- **Box merging.** -/
theorem exists_sep (n m : ℕ) : ∀ (bs : List Box), (∀ B ∈ bs, B.wf ∧ B.r2 < n ∧ B.c2 < m) →
    ∃ cs : List Box, (∀ B ∈ cs, B.wf ∧ B.r2 < n ∧ B.c2 < m) ∧ (∀ i j, U bs i j → U cs i j) ∧
      (∀ B ∈ cs, ∀ B' ∈ cs, B = B' ∨ far B B') ∧ wsum cs ≤ wsum bs := by
  intro bs
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | _ len ih =>
    intro hwf
    by_cases hs : ∀ B ∈ bs, ∀ B' ∈ bs, B = B' ∨ far B B'
    · exact ⟨bs, hwf, fun _ _ h => h, hs, le_rfl⟩
    push Not at hs
    obtain ⟨B, hB, B', hB', hne, hnf⟩ := hs
    have hB'e : B' ∈ bs.erase B := (List.mem_erase_of_ne (Ne.symm hne)).mpr hB'
    set rest := (bs.erase B).erase B'
    have hp : bs.Perm (B :: B' :: rest) :=
      (List.perm_cons_erase hB).trans (List.Perm.cons _ (List.perm_cons_erase hB'e))
    have hlen : (merge B B' :: rest).length < len := by
      have := hp.length_eq; simp at this ⊢; omega
    have hrest : ∀ C ∈ rest, C ∈ bs := fun C hC => List.mem_of_mem_erase (List.mem_of_mem_erase hC)
    obtain ⟨w1, g1, g1'⟩ := hwf B hB
    obtain ⟨w2, g2, g2'⟩ := hwf B' hB'
    have hwf' : ∀ C ∈ merge B B' :: rest, C.wf ∧ C.r2 < n ∧ C.c2 < m := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · unfold Box.wf at w1 w2 ⊢; simp only [merge]; omega
      · exact hwf C (hrest C hC)
    obtain ⟨cs, h1, h2, h3, h4⟩ := ih _ hlen (merge B B' :: rest) rfl hwf'
    refine ⟨cs, h1, ?_, h3, ?_⟩
    · intro i j ⟨C, hC, hm⟩
      apply h2
      have hC' := hp.subset hC
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact ⟨merge C B', List.mem_cons_self, by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      rcases List.mem_cons.mp hC' with rfl | hC'
      · exact ⟨merge B C, List.mem_cons_self, by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      · exact ⟨C, List.mem_cons_of_mem _ hC', hm⟩
    · have e1 : wsum bs = B.wt + B'.wt + wsum rest := by
        rw [wsum_perm hp]; simp [wsum]; ring
      have e2 : wsum (merge B B' :: rest) = (merge B B').wt + wsum rest := by simp [wsum]
      have := merge_wt w1 w2 hnf
      omega

/-- **General lower bound** `γ_c(G(n,m)) ≥ (n+m+2)/4`. -/
theorem lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (S : Finset (Fin n × Fin m))
    (hS : Contaminating S) : n + m + 2 ≤ 4 * S.card := by
  let bs0 : List Box := S.toList.map (fun p => ⟨p.1, p.1, p.2, p.2⟩)
  have hwf0 : ∀ B ∈ bs0, B.wf ∧ B.r2 < n ∧ B.c2 < m := by
    intro B hB
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hB
    exact ⟨⟨le_rfl, le_rfl⟩, p.1.isLt, p.2.isLt⟩
  have hw0 : wsum bs0 = 4 * S.card := by
    simp only [wsum, bs0, List.map_map]
    have : ∀ p ∈ S.toList, (Box.wt ∘ fun p : Fin n × Fin m => (⟨p.1, p.1, p.2, p.2⟩ : Box)) p = 4 := by
      intro p _; simp [Box.wt]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp [mul_comm]
  obtain ⟨cs, hcwf, hcov, hcsep, hcw⟩ := exists_sep n m bs0 hwf0
  have hcl := stable n m cs hcsep
  have hSin : ∀ a b, InS S a b → U cs a b := by
    intro a b ⟨ha, hb, hmem⟩
    apply hcov
    exact ⟨⟨a, a, b, b⟩, List.mem_map.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_toList.mpr hmem, rfl⟩,
      by simp [Box.mem]⟩
  have hall : ∀ i j, i < n → j < m → U cs i j := fun i j hi hj =>
    hS (⟨i, hi⟩, ⟨j, hj⟩) (U cs) hSin hcl
  obtain ⟨B, hB, hB0⟩ := hall 0 0 hn hm
  obtain ⟨w, hr, hc⟩ := hcwf B hB
  have hrow : B.r2 = n - 1 := by
    by_contra hne
    have hlt : B.r2 + 1 < n := by omega
    obtain ⟨B', hB', h'⟩ := hall (B.r2 + 1) 0 hlt hm
    rcases hcsep B hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hcol : B.c2 = m - 1 := by
    by_contra hne
    have hlt : B.c2 + 1 < m := by omega
    obtain ⟨B', hB', h'⟩ := hall 0 (B.c2 + 1) hn hlt
    rcases hcsep B hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hBw : B.wt = n + m + 2 := by
    unfold Box.mem at hB0; simp only [Box.wt]; omega
  have hle : B.wt ≤ wsum cs := List.le_sum_of_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)
  omega


/-! ## Tightness: minimum sets on odd squares are permutation configurations -/

structure PB where
  box : Box
  pts : Finset (ℕ × ℕ)

def Good (x : PB) : Prop :=
  0 < x.pts.card ∧ x.box.r2 = x.box.r1 + 2 * (x.pts.card - 1) ∧
  x.box.c2 = x.box.c1 + 2 * (x.pts.card - 1) ∧
  (∀ p ∈ x.pts, ∃ a b, p.1 = x.box.r1 + 2 * a ∧ p.2 = x.box.c1 + 2 * b ∧
      a < x.pts.card ∧ b < x.pts.card) ∧
  (∀ p ∈ x.pts, ∀ q ∈ x.pts, p.1 = q.1 → p = q) ∧ (∀ p ∈ x.pts, ∀ q ∈ x.pts, p.2 = q.2 → p = q)

def bx (xs : List PB) : List Box := xs.map PB.box
def csum (xs : List PB) : ℕ := (xs.map (fun x => x.pts.card)).sum
def PU (xs : List PB) (p : ℕ × ℕ) : Prop := ∃ x ∈ xs, p ∈ x.pts

def mergeP (x y : PB) : PB := ⟨merge x.box y.box, x.pts ∪ y.pts⟩

theorem tight_cases {A B : Box} (hA : A.wf) (hB : B.wf) (hn : ¬ far A B)
    (he : (merge A B).wt = A.wt + B.wt) :
    (B.r1 = A.r2 + 2 ∨ A.r1 = B.r2 + 2) ∧ (B.c1 = A.c2 + 2 ∨ A.c1 = B.c2 + 2) := by
  unfold far at hn; unfold Box.wf at hA hB
  simp only [Box.wt, merge] at he
  omega

theorem good_wf {x : PB} (h : Good x) : x.box.wf := by
  obtain ⟨_, h1, h2, _⟩ := h; unfold Box.wf; omega

theorem good_merge {x y : PB} (hx : Good x) (hy : Good y) (hn : ¬ far x.box y.box)
    (he : (merge x.box y.box).wt = x.box.wt + y.box.wt) :
    Good (mergeP x y) ∧ (mergeP x y).pts.card = x.pts.card + y.pts.card := by
  obtain ⟨hR, hC⟩ := tight_cases (good_wf hx) (good_wf hy) hn he
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hy
  -- rows of x and y are in disjoint ranges
  have rowsep : ∀ p ∈ x.pts, ∀ q ∈ y.pts, p.1 ≠ q.1 := by
    intro p hp q hq
    obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
    obtain ⟨a', b', qa, qb, ha', hb'⟩ := y3 q hq
    rw [pa, qa]; omega
  have hdisj : Disjoint x.pts y.pts := by
    rw [Finset.disjoint_left]; intro p hp hq; exact rowsep p hp p hq rfl
  have hcard : (x.pts ∪ y.pts).card = x.pts.card + y.pts.card := Finset.card_union_of_disjoint hdisj
  refine ⟨?_, hcard⟩
  simp only [Good, mergeP, merge, hcard]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
      rcases hR with hR | hR <;> rcases hC with hC | hC
      · exact ⟨a, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b + y.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + y.pts.card, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + y.pts.card, b + y.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
    · obtain ⟨a, b, pa, pb, ha, hb⟩ := y3 p hp
      rcases hR with hR | hR <;> rcases hC with hC | hC
      · exact ⟨a + x.pts.card, b + x.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a + x.pts.card, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b + x.pts.card, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
      · exact ⟨a, b, by rw [pa]; omega, by rw [pb]; omega, by omega, by omega⟩
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact x4 p hp q hq hpq
    · exact absurd hpq (rowsep p hp q hq)
    · exact absurd hpq.symm (rowsep q hq p hp)
    · exact y4 p hp q hq hpq
  · have colsep : ∀ p ∈ x.pts, ∀ q ∈ y.pts, p.2 ≠ q.2 := by
      intro p hp q hq
      obtain ⟨a, b, pa, pb, ha, hb⟩ := x3 p hp
      obtain ⟨a', b', qa, qb, ha', hb'⟩ := y3 q hq
      rw [pb, qb]; omega
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact x5 p hp q hq hpq
    · exact absurd hpq (colsep p hp q hq)
    · exact absurd hpq.symm (colsep q hq p hp)
    · exact y5 p hp q hq hpq

theorem exists_sep2 (n m : ℕ) : ∀ (xs : List PB),
    (∀ x ∈ xs, Good x ∧ x.box.r2 < n ∧ x.box.c2 < m) →
    ∃ cs : List PB, (∀ x ∈ cs, x.box.wf ∧ x.box.r2 < n ∧ x.box.c2 < m) ∧
      (∀ i j, U (bx xs) i j → U (bx cs) i j) ∧
      (∀ B ∈ bx cs, ∀ B' ∈ bx cs, B = B' ∨ far B B') ∧ wsum (bx cs) ≤ wsum (bx xs) ∧
      (wsum (bx cs) < wsum (bx xs) ∨
        ((∀ x ∈ cs, Good x) ∧ (∀ p, PU cs p ↔ PU xs p) ∧ csum cs = csum xs)) := by
  intro xs
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ len ih =>
    intro hg
    by_cases hs : ∀ B ∈ bx xs, ∀ B' ∈ bx xs, B = B' ∨ far B B'
    · refine ⟨xs, fun x hx => ⟨good_wf (hg x hx).1, (hg x hx).2⟩, fun _ _ h => h, hs, le_rfl,
        Or.inr ⟨fun x hx => (hg x hx).1, fun _ => Iff.rfl, rfl⟩⟩
    push Not at hs
    obtain ⟨B, hB, B', hB', hne, hnf⟩ := hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hB'
    have hxy : x ≠ y := fun e => hne (by rw [e])
    have hye : y ∈ xs.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
    set rest := (xs.erase x).erase y
    have hp : xs.Perm (x :: y :: rest) :=
      (List.perm_cons_erase hx).trans (List.Perm.cons _ (List.perm_cons_erase hye))
    have hrest : ∀ z ∈ rest, z ∈ xs := fun z hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have hlen : (mergeP x y :: rest).length < len := by
      have := hp.length_eq; simp at this ⊢; omega
    obtain ⟨gx, x1, x2⟩ := hg x hx
    obtain ⟨gy, y1, y2⟩ := hg y hy
    have wx := good_wf gx
    have wy := good_wf gy
    have hmw := merge_wt wx wy hnf
    have e1 : wsum (bx xs) = x.box.wt + y.box.wt + wsum (bx rest) := by
      show wsum (xs.map PB.box) = _
      rw [wsum_perm (hp.map PB.box)]; simp [wsum, bx]; ring
    have e2 : wsum (bx (mergeP x y :: rest)) = (merge x.box y.box).wt + wsum (bx rest) := by
      simp [wsum, bx, mergeP]
    have hcov : ∀ i j, U (bx xs) i j → U (bx (mergeP x y :: rest)) i j := by
      intro i j ⟨C, hC, hm⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hC
      have hz' := hp.subset hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact ⟨merge z.box y.box, by simp [bx, mergeP],
          by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact ⟨merge x.box z.box, by simp [bx, mergeP],
          by unfold Box.mem at hm ⊢; simp only [merge]; omega⟩
      · exact ⟨z.box, by simp [bx]; exact Or.inr ⟨z, hz', rfl⟩, hm⟩
    have hbd : (merge x.box y.box).r2 < n ∧ (merge x.box y.box).c2 < m := by
      simp only [merge]; omega
    by_cases htight : (merge x.box y.box).wt = x.box.wt + y.box.wt
    · obtain ⟨gm, hmc⟩ := good_merge gx gy hnf htight
      have hg' : ∀ z ∈ mergeP x y :: rest, Good z ∧ z.box.r2 < n ∧ z.box.c2 < m := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨gm, hbd⟩
        · exact hg z (hrest z hz)
      obtain ⟨cs, c1, c2, c3, c4, c5⟩ := ih _ hlen (mergeP x y :: rest) rfl hg'
      refine ⟨cs, c1, fun i j h => c2 i j (hcov i j h), c3, by omega, ?_⟩
      rcases c5 with c5 | ⟨c5, c6, c7⟩
      · left; omega
      · right
        refine ⟨c5, ?_, ?_⟩
        · intro p
          rw [c6]
          constructor
          · rintro ⟨z, hz, hpz⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · rcases Finset.mem_union.mp hpz with h | h
              · exact ⟨x, hx, h⟩
              · exact ⟨y, hy, h⟩
            · exact ⟨z, hrest z hz, hpz⟩
          · rintro ⟨z, hz, hpz⟩
            have hz' := hp.subset hz
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact ⟨mergeP z y, List.mem_cons_self, Finset.mem_union_left _ hpz⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact ⟨mergeP x z, List.mem_cons_self, Finset.mem_union_right _ hpz⟩
            · exact ⟨z, List.mem_cons_of_mem _ hz', hpz⟩
        · rw [c7]
          have : csum xs = x.pts.card + y.pts.card + csum rest := by
            unfold csum; rw [(hp.map _).sum_eq]; simp; ring
          rw [this]; simp [csum, hmc]
    · have hg' : ∀ z ∈ mergeP x y :: rest, z.box.wf ∧ z.box.r2 < n ∧ z.box.c2 < m := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · unfold Box.wf at wx wy ⊢; simp only [mergeP, merge]; omega
        · have := hg z (hrest z hz); exact ⟨good_wf this.1, this.2⟩
      obtain ⟨cs, c1, c2, c3, c4⟩ := exists_sep n m (bx (mergeP x y :: rest))
        (by intro B hB; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hB; exact hg' z hz)
      -- re-wrap boxes as PB with empty point sets
      have hbx : bx (cs.map (fun B => (⟨B, ∅⟩ : PB))) = cs := by
        simp only [bx, List.map_map]; exact List.map_id cs
      refine ⟨cs.map (fun B => ⟨B, ∅⟩), ?_, ?_, ?_, ?_, Or.inl ?_⟩
      · intro z hz; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hz; exact c1 B hB
      · intro i j h; rw [hbx]; exact c2 i j (hcov i j h)
      · rw [hbx]; exact c3
      · rw [hbx]; omega
      · rw [hbx]; omega

/-- **Minimum contaminating sets of `G(2k+1,2k+1)` are permutation configurations**: if `|S| = k+1`
then all points have even coordinates and no two share a row or a column. -/
theorem tight_square (k : ℕ) (S : Finset (Fin (2*k+1) × Fin (2*k+1))) (hS : Contaminating S)
    (hcard : S.card = k + 1) :
    (∀ p ∈ S, Even p.1.val ∧ Even p.2.val) ∧ (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
    (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) := by
  let f : Fin (2*k+1) × Fin (2*k+1) → ℕ × ℕ := fun p => (p.1.val, p.2.val)
  have finj : Function.Injective f := by
    intro p q h; simp only [f, Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  let xs0 : List PB := S.toList.map (fun p => ⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩)
  have hg0 : ∀ x ∈ xs0, Good x ∧ x.box.r2 < (2*k+1) ∧ x.box.c2 < (2*k+1) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, p.1.isLt, p.2.isLt⟩
    simp only [Good, Finset.card_singleton]
    refine ⟨by norm_num, by simp, by simp, ?_, ?_, ?_⟩
    · intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨0, 0, by simp [f], by simp [f], by norm_num, by norm_num⟩
    · intro q hq r hr _; rw [Finset.mem_singleton] at hq hr; rw [hq, hr]
    · intro q hq r hr _; rw [Finset.mem_singleton] at hq hr; rw [hq, hr]
  have hw0 : wsum (bx xs0) = 4 * S.card := by
    simp only [wsum, bx, xs0, List.map_map]
    have : ∀ p ∈ S.toList, (Box.wt ∘ PB.box ∘ fun p : Fin (2*k+1) × Fin (2*k+1) =>
        (⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩ : PB)) p = 4 := by
      intro p _; simp [Box.wt]
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp [mul_comm]
  have hc0 : csum xs0 = S.card := by
    simp only [csum, xs0, List.map_map]
    have : ∀ p ∈ S.toList, ((fun x : PB => x.pts.card) ∘ fun p : Fin (2*k+1) × Fin (2*k+1) =>
        (⟨⟨p.1, p.1, p.2, p.2⟩, {f p}⟩ : PB)) p = 1 := by
      intro p _; simp
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, Finset.length_toList]
    simp
  have hpu0 : ∀ q, PU xs0 q ↔ q ∈ S.image f := by
    intro q
    simp only [PU, xs0, List.mem_map, Finset.mem_toList, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨p, hp, rfl⟩, hq⟩; rw [Finset.mem_singleton] at hq; exact ⟨p, hp, hq.symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, Finset.mem_singleton_self _⟩
  obtain ⟨cs, hcwf, hcov, hcsep, hcw, halt⟩ := exists_sep2 (2*k+1) (2*k+1) xs0 hg0
  have hcl := stable (2*k+1) (2*k+1) (bx cs) hcsep
  have hSin : ∀ a b, InS S a b → U (bx cs) a b := by
    intro a b ⟨ha, hb, hmem⟩
    apply hcov
    refine ⟨⟨a, a, b, b⟩, ?_, by simp [Box.mem]⟩
    simp only [bx, xs0, List.map_map, List.mem_map, Finset.mem_toList]
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hmem, rfl⟩
  have hall : ∀ i j, i < (2*k+1) → j < (2*k+1) → U (bx cs) i j := fun i j hi hj =>
    hS (⟨i, hi⟩, ⟨j, hj⟩) (U (bx cs)) hSin hcl
  obtain ⟨B, hB, hB0⟩ := hall 0 0 (by omega) (by omega)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
  obtain ⟨w, hr, hc⟩ := hcwf x hx
  have hrow : x.box.r2 = (2*k+1) - 1 := by
    by_contra hne
    obtain ⟨B', hB', h'⟩ := hall (x.box.r2 + 1) 0 (by omega) (by omega)
    rcases hcsep x.box hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hcol : x.box.c2 = (2*k+1) - 1 := by
    by_contra hne
    obtain ⟨B', hB', h'⟩ := hall 0 (x.box.c2 + 1) (by omega) (by omega)
    rcases hcsep x.box hB B' hB' with rfl | hf
    · unfold Box.mem at h'; omega
    · unfold far at hf; unfold Box.mem at h' hB0; omega
  have hBw : x.box.wt = (2*k+1) + (2*k+1) + 2 := by unfold Box.mem at hB0; simp only [Box.wt]; omega
  have hle : x.box.wt ≤ wsum (bx cs) := List.le_sum_of_mem (List.mem_map.mpr ⟨x.box, hB, rfl⟩)
  rcases halt with hlt | ⟨hgood, hpu, hcs⟩
  · omega
  have gx := hgood x hx
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gx
  have hr1 : x.box.r1 = 0 := by unfold Box.mem at hB0; omega
  have hc1 : x.box.c1 = 0 := by unfold Box.mem at hB0; omega
  have hxc : x.pts.card = k + 1 := by omega
  -- x.pts ⊆ image of S, and has the same size, so equals it
  have hsub : x.pts ⊆ S.image f := by
    intro q hq; exact (hpu0 q).mp ((hpu q).mp ⟨x, hx, hq⟩)
  have himg : (S.image f).card = k + 1 := by rw [Finset.card_image_of_injective _ finj, hcard]
  have heq : x.pts = S.image f := Finset.eq_of_subset_of_card_le hsub (by rw [himg, hxc])
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    obtain ⟨a, b, pa, pb, -, -⟩ := g3 _ this
    simp only [f] at pa pb
    rw [hr1] at pa; rw [hc1] at pb
    exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩
  · intro p hp q hq hpq
    have h1 : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    have h2 : f q ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hq
    exact finj (g4 _ h1 _ h2 (by simp [f, hpq]))
  · intro p hp q hq hpq
    have h1 : f p ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hp
    have h2 : f q ∈ x.pts := by rw [heq]; exact Finset.mem_image_of_mem f hq
    exact finj (g5 _ h1 _ h2 (by simp [f, hpq]))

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

/-! ## Theorem B (⇒): a non-separable permutation configuration does not contaminate -/

open SepPerm

/-- consecutive slice of a list -/
def sl (L : List ℕ) (c e : ℕ) : List ℕ := (L.drop c).take e

theorem mem_sl {L : List ℕ} {c e x : ℕ} (h : x ∈ sl L c e) :
    ∃ j, c ≤ j ∧ j < c + e ∧ L[j]? = some x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  unfold sl at hi
  rw [List.getElem?_take] at hi
  split_ifs at hi with h1
  · rw [List.getElem?_drop] at hi; exact ⟨c + i, by omega, by omega, hi⟩

theorem sl_add (L : List ℕ) (c e1 e2 : ℕ) : sl L c (e1 + e2) = sl L c e1 ++ sl L (c + e1) e2 := by
  simp only [sl, List.take_add, List.drop_drop]
  try (congr 3; omega)

theorem sl_length (L : List ℕ) (c e : ℕ) (h : c + e ≤ L.length) : (sl L c e).length = e := by
  simp [sl]; omega

/-- a box is the (doubled) bounding box of an interval block of `L` whose pattern is separable -/
def Blk (L : List ℕ) (k : ℕ) (B : Box) : Prop :=
  ∃ a b c d, B = ⟨2*a, 2*b, 2*c, 2*d⟩ ∧ a ≤ b ∧ c ≤ d ∧ d ≤ k ∧ b + c = a + d ∧
    (∀ j v, c ≤ j → j ≤ d → L[j]? = some v → a ≤ v ∧ v ≤ b) ∧
    IsSep ((sl L c (d + 1 - c)).map (· - a))

def DisjR (B B' : Box) : Prop := (B.c2 < B'.c1 ∨ B'.c2 < B.c1) ∧ (B.r2 < B'.r1 ∨ B'.r2 < B.r1)

def Inv (L : List ℕ) (k : ℕ) (l : List Box) : Prop := (∀ B ∈ l, Blk L k B) ∧ l.Pairwise DisjR

theorem disjR_symm {B B' : Box} (h : DisjR B B') : DisjR B' B := ⟨h.1.symm, h.2.symm⟩

theorem merge_comm (B B' : Box) : merge B B' = merge B' B := by
  cases B; cases B'; simp only [merge, Box.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem blk_join {L : List ℕ} {k a b c d a' b' d' : ℕ} (hlen : L.length = k + 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hdk : d ≤ k) (he : b + c = a + d)
    (hv : ∀ j v, c ≤ j → j ≤ d → L[j]? = some v → a ≤ v ∧ v ≤ b)
    (hs : IsSep ((sl L c (d + 1 - c)).map (· - a)))
    (hab' : a' ≤ b') (hcd' : d + 1 ≤ d') (hdk' : d' ≤ k) (he' : b' + (d + 1) = a' + d')
    (hv' : ∀ j v, d + 1 ≤ j → j ≤ d' → L[j]? = some v → a' ≤ v ∧ v ≤ b')
    (hs' : IsSep ((sl L (d + 1) (d' + 1 - (d + 1))).map (· - a')))
    (hadj : a' = b + 1 ∨ b' + 1 = a) :
    Blk L k (merge ⟨2*a, 2*b, 2*c, 2*d⟩ ⟨2*a', 2*b', 2*(d+1), 2*d'⟩) := by
  have hsplit : sl L c (d' + 1 - c) = sl L c (d + 1 - c) ++ sl L (d + 1) (d' + 1 - (d + 1)) := by
    rw [show d' + 1 - c = (d + 1 - c) + (d' + 1 - (d + 1)) by omega, sl_add,
      show c + (d + 1 - c) = d + 1 by omega]
  have hl1 : (sl L c (d + 1 - c)).length = d + 1 - c := sl_length _ _ _ (by omega)
  have hl2 : (sl L (d + 1) (d' + 1 - (d + 1))).length = d' + 1 - (d + 1) := sl_length _ _ _ (by omega)
  rcases hadj with hadj | hadj
  · subst hadj
    refine ⟨a, b', c, d', ?_, by omega, by omega, hdk', by omega, ?_, ?_⟩
    · simp only [merge, Box.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · intro j v h1 h2 hj
      by_cases hjd : j ≤ d
      · have := hv j v h1 hjd hj; omega
      · have := hv' j v (by omega) h2 hj; omega
    · rw [hsplit, List.map_append]
      have key : (sl L (d + 1) (d' + 1 - (d + 1))).map (· - a) =
          ((sl L (d + 1) (d' + 1 - (d + 1))).map (· - (b + 1))).map
            (· + ((sl L c (d + 1 - c)).map (· - a)).length) := by
        rw [List.map_map, List.length_map, hl1]
        apply List.map_congr_left
        intro x hx
        obtain ⟨j, hj1, hj2, hj⟩ := mem_sl hx
        have := hv' j x hj1 (by omega) hj
        simp only [Function.comp]; omega
      rw [key]; exact IsSep.pl hs hs'
  · refine ⟨a', b, c, d', ?_, by omega, by omega, hdk', by omega, ?_, ?_⟩
    · simp only [merge, Box.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · intro j v h1 h2 hj
      by_cases hjd : j ≤ d
      · have := hv j v h1 hjd hj; omega
      · have := hv' j v (by omega) h2 hj; omega
    · rw [hsplit, List.map_append]
      have key : (sl L c (d + 1 - c)).map (· - a') =
          ((sl L c (d + 1 - c)).map (· - a)).map
            (· + ((sl L (d + 1) (d' + 1 - (d + 1))).map (· - a')).length) := by
        rw [List.map_map, List.length_map, hl2]
        apply List.map_congr_left
        intro x hx
        obtain ⟨j, hj1, hj2, hj⟩ := mem_sl hx
        have := hv j x hj1 (by omega) hj
        simp only [Function.comp]; omega
      rw [key]; exact IsSep.mi hs hs'

theorem blk_merge {L : List ℕ} {k : ℕ} {B B' : Box} (hlen : L.length = k + 1)
    (bB : Blk L k B) (bB' : Blk L k B') (hd : DisjR B B') (hnf : ¬ far B B') :
    Blk L k (merge B B') := by
  obtain ⟨a, b, c, d, rfl, hab, hcd, hdk, he, hv, hs⟩ := bB
  obtain ⟨a', b', c', d', rfl, hab', hcd', hdk', he', hv', hs'⟩ := bB'
  simp only [DisjR, far] at hd hnf
  obtain ⟨hc, hr⟩ := hd
  rcases hc with hc | hc
  · obtain rfl : c' = d + 1 := by omega
    have hadj : a' = b + 1 ∨ b' + 1 = a := by
      rcases hr with h | h
      · left; omega
      · right; omega
    exact blk_join hlen hab hcd hdk he hv hs hab' hcd' hdk' he' hv' hs' hadj
  · obtain rfl : c = d' + 1 := by omega
    have hadj : a = b' + 1 ∨ b + 1 = a' := by
      rcases hr with h | h
      · right; omega
      · left; omega
    rw [merge_comm]
    exact blk_join hlen hab' hcd' hdk' he' hv' hs' hab hcd hdk he hv hs hadj

theorem disj_merge {L : List ℕ} {k : ℕ} {B B' C : Box} (bB : Blk L k B) (bB' : Blk L k B')
    (bC : Blk L k C) (hd : DisjR B B') (hnf : ¬ far B B') (h1 : DisjR B C) (h2 : DisjR B' C) :
    DisjR (merge B B') C := by
  obtain ⟨a, b, c, d, rfl, hab, hcd, -, -, -, -⟩ := bB
  obtain ⟨a', b', c', d', rfl, hab', hcd', -, -, -, -⟩ := bB'
  obtain ⟨a'', b'', c'', d'', rfl, hab'', hcd'', -, -, -, -⟩ := bC
  simp only [DisjR, far, merge] at *
  omega

theorem inv_perm {L : List ℕ} {k : ℕ} {l l' : List Box} (hp : l.Perm l') (h : Inv L k l) :
    Inv L k l' :=
  ⟨fun B hB => h.1 B (hp.symm.subset hB), (hp.pairwise_iff (by intro x y h; exact disjR_symm h)).mp h.2⟩

theorem inv_merge {L : List ℕ} {k : ℕ} {B B' : Box} {rest : List Box} (hlen : L.length = k + 1)
    (hnf : ¬ far B B') (h : Inv L k (B :: B' :: rest)) : Inv L k (merge B B' :: rest) := by
  obtain ⟨hb, hp⟩ := h
  rw [List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨hpB, hpB', hpr⟩ := hp
  have hBB' : DisjR B B' := hpB B' (by simp)
  have bB := hb B (by simp)
  have bB' := hb B' (by simp)
  refine ⟨?_, ?_⟩
  · intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact blk_merge hlen bB bB' hBB' hnf
    · exact hb C (by simp [hC])
  · rw [List.pairwise_cons]
    exact ⟨fun C hC => disj_merge bB bB' (hb C (by simp [hC])) hBB' hnf (hpB C (by simp [hC]))
      (hpB' C hC), hpr⟩

/-- box merging with an arbitrary invariant preserved by merging close boxes -/
theorem exists_sepI (I : List Box → Prop) (hperm : ∀ l l', l.Perm l' → I l → I l')
    (hmerge : ∀ B B' rest, ¬ far B B' → I (B :: B' :: rest) → I (merge B B' :: rest)) :
    ∀ bs, I bs → ∃ cs, I cs ∧ (∀ i j, U bs i j → U cs i j) ∧
      (∀ B ∈ cs, ∀ B' ∈ cs, B = B' ∨ far B B') := by
  intro bs
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | _ len ih =>
    intro hI
    by_cases hs : ∀ B ∈ bs, ∀ B' ∈ bs, B = B' ∨ far B B'
    · exact ⟨bs, hI, fun _ _ h => h, hs⟩
    push Not at hs
    obtain ⟨B, hB, B', hB', hne, hnf⟩ := hs
    have hB'e : B' ∈ bs.erase B := (List.mem_erase_of_ne (Ne.symm hne)).mpr hB'
    set rest := (bs.erase B).erase B'
    have hp : bs.Perm (B :: B' :: rest) :=
      (List.perm_cons_erase hB).trans (List.Perm.cons _ (List.perm_cons_erase hB'e))
    have hlen : (merge B B' :: rest).length < len := by
      have := hp.length_eq; simp at this ⊢; omega
    obtain ⟨cs, h1, h2, h3⟩ := ih _ hlen _ rfl (hmerge B B' rest hnf (hperm _ _ hp hI))
    refine ⟨cs, h1, ?_, h3⟩
    rintro i j ⟨C, hC, hm⟩
    apply h2
    rcases List.mem_cons.mp (hp.subset hC) with hCB | hC'
    · subst hCB
      exact ⟨merge C B', by simp, by simp only [Box.mem, merge] at hm ⊢; omega⟩
    rcases List.mem_cons.mp hC' with hCB | hC''
    · subst hCB
      exact ⟨merge B C, by simp, by simp only [Box.mem, merge] at hm ⊢; omega⟩
    · exact ⟨C, by simp [hC''], hm⟩

/-- **Theorem B (⇒)**: if the configuration `{(2·L[t], 2t)}` of a permutation `L` of `{0,…,k}`
contaminates `G(2k+1, 2k+1)`, then `L` is separable. -/
theorem thmB_onlyif (k : ℕ) (L : List ℕ) (hL : L.Perm (List.range (k+1)))
    (S : Finset (Fin (2*k+1) × Fin (2*k+1)))
    (hS : ∀ i j, InS S i j → ∃ t v, L[t]? = some v ∧ i = 2 * v ∧ j = 2 * t)
    (hcon : Contaminating S) : IsSep L := by
  have hlen : L.length = k + 1 := by simpa using hL.length_eq
  have hnd : L.Nodup := hL.nodup_iff.mpr List.nodup_range
  let bx0 : ℕ → Box := fun t => ⟨2 * L.getD t 0, 2 * L.getD t 0, 2 * t, 2 * t⟩
  have hI0 : Inv L k ((List.range (k+1)).map bx0) := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hB
      rw [List.mem_range] at ht
      have ht' : t < L.length := by omega
      have hg : L.getD t 0 = L[t] := List.getD_eq_getElem _ _ ht'
      refine ⟨L[t], L[t], t, t, by simp only [bx0, hg], le_rfl, le_rfl, by omega, rfl, ?_, ?_⟩
      · intro j v h1 h2 hj
        obtain rfl : j = t := by omega
        rw [List.getElem?_eq_getElem ht'] at hj
        simp at hj; omega
      · have : sl L t (t + 1 - t) = [L[t]] := by
          rw [sl, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons ht']; rfl
        rw [this]; simpa using IsSep.one
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range (n := k+1)).imp_of_mem ?_
      intro s t hs ht hst
      rw [List.mem_range] at hs ht
      have hne : L.getD s 0 ≠ L.getD t 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        intro h; have := (hnd.getElem_inj_iff).mp h; omega
      simp only [DisjR, bx0]; omega
  obtain ⟨cs, hI, hcov, hsep⟩ := exists_sepI (Inv L k) (fun l l' hp h => inv_perm hp h)
    (fun B B' rest hnf h => inv_merge hlen hnf h) _ hI0
  have hcl : Closed (2*k+1) (2*k+1) (U cs) := stable _ _ cs hsep
  have hall : ∀ i j, i < 2*k+1 → j < 2*k+1 → U cs i j := by
    intro i j hi hj
    refine hcon (⟨i, hi⟩, ⟨j, hj⟩) (U cs) ?_ hcl
    intro a b hab
    obtain ⟨t, v, htv, rfl, rfl⟩ := hS a b hab
    have ht : t < L.length := by
      by_contra h; push Not at h; rw [List.getElem?_eq_none h] at htv; cases htv
    apply hcov
    have hg : L.getD t 0 = v := by rw [List.getD_eq_getElem?_getD, htv]; rfl
    refine ⟨bx0 t, List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    simp only [Box.mem, bx0, hg]; omega
  obtain ⟨B, hB, hm⟩ := hall 0 0 (by omega) (by omega)
  obtain ⟨a, b, c, d, rfl, hab, hcd, hdk, he, hv, hs⟩ := hI.1 B hB
  simp only [Box.mem] at hm
  obtain rfl : a = 0 := by omega
  obtain rfl : c = 0 := by omega
  obtain rfl : d = k := by
    by_contra hne
    obtain ⟨B', hB', hm'⟩ := hall 0 (2*d+1) (by omega) (by omega)
    rcases hsep _ hB _ hB' with h | h
    · subst h; simp only [Box.mem] at hm'; omega
    · simp only [far, Box.mem] at h hm'; omega
  have : (sl L 0 (d + 1 - 0)).map (· - 0) = L := by
    simp only [sl, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (by omega)]; simp
  rw [this] at hs; exact hs

/-- **Theorem B**: the configuration of a permutation of `{0,…,k}` contaminates the odd square
iff the permutation is separable. -/
theorem thmB (k : ℕ) (L : List ℕ) (hL : L.Perm (List.range (k+1)))
    (S : Finset (Fin (2*k+1) × Fin (2*k+1)))
    (hS : ∀ i j, InS S i j ↔ ∃ t v, L[t]? = some v ∧ i = 2 * v ∧ j = 2 * t) :
    Contaminating S ↔ IsSep L := by
  have hlen : L.length = k + 1 := by simpa using hL.length_eq
  refine ⟨thmB_onlyif k L hL S (fun i j h => (hS i j).mp h), fun h => thmB_if k L h hlen S ?_⟩
  intro t v htv
  exact (hS _ _).mpr ⟨t, v, htv, rfl, rfl⟩

/-! ## Conjecture 3: assembly -/

/-- the configuration `{(2·L[t], 2t)}` as a subset of the odd square -/
def cfg (k : ℕ) (L : List ℕ) : Finset (Fin (2*k+1) × Fin (2*k+1)) :=
  (Finset.univ : Finset (Fin (k+1))).image
    (fun t => (⟨(2 * L.getD t.val 0) % (2*k+1), Nat.mod_lt _ (by omega)⟩, ⟨2 * t.val, by omega⟩))

theorem mem_iff_InS {n m : ℕ} (S : Finset (Fin n × Fin m)) (p : Fin n × Fin m) :
    p ∈ S ↔ InS S p.1.val p.2.val := ⟨fun h => ⟨p.1.isLt, p.2.isLt, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem cfg_card (k : ℕ) (L : List ℕ) : (cfg k L).card = k + 1 := by
  unfold cfg
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro s t h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem InS_cfg (k : ℕ) (L : List ℕ) (hL : L.Perm (List.range (k+1))) (i j : ℕ) :
    InS (cfg k L) i j ↔ ∃ t v, L[t]? = some v ∧ i = 2 * v ∧ j = 2 * t := by
  have hlen : L.length = k + 1 := by simpa using hL.length_eq
  constructor
  · rintro ⟨hi, hj, h⟩
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at ht
    have htl : t.val < L.length := by omega
    have hv : L[t.val] < k + 1 := by
      have := hL.subset (List.getElem_mem htl); simpa using this
    rw [List.getD_eq_getElem _ _ htl, Nat.mod_eq_of_lt (by omega)] at ht
    exact ⟨t.val, L[t.val], List.getElem?_eq_getElem htl, ht.1.symm, ht.2.symm⟩
  · rintro ⟨t, v, htv, rfl, rfl⟩
    have htl : t < L.length := by
      by_contra h; push Not at h; rw [List.getElem?_eq_none h] at htv; cases htv
    have hv : v < k + 1 := by
      have := hL.subset (List.mem_of_getElem? htv); simpa using this
    refine ⟨by omega, by omega, Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, ?_⟩⟩
    have hg : L.getD t 0 = v := by rw [List.getD_eq_getElem?_getD, htv]; rfl
    refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
    show (2 * L.getD t 0) % (2*k+1) = 2 * v
    rw [hg]; exact Nat.mod_eq_of_lt (by omega)

/-- every contaminating set of `G(2k+1, 2k+1)` has at least `k+1` cells -/
theorem conj3_lower (k : ℕ) (S : Finset (Fin (2*k+1) × Fin (2*k+1))) (hS : Contaminating S) :
    k + 1 ≤ S.card := by
  have := lower_bound (n := 2*k+1) (m := 2*k+1) (by omega) (by omega) S hS
  omega

/-- **Conjecture 3 (arXiv:2509.12756)**: the number of contaminating sets of `G(2k+1, 2k+1)` of size
`k+1` (the minimum, by `conj3_lower`) is the large Schröder number `r_k`. -/
theorem conj3_count (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin (2*k+1) × Fin (2*k+1)))).filter
      (fun S => S.card = k + 1 ∧ Contaminating S)).card = SepPerm.schroeder k := by
  rw [← SepPerm.card_SepF k]
  symm
  apply Finset.card_bij (fun L _ => cfg k L)
  · intro L hL
    rw [SepPerm.mem_SepF] at hL
    have hp := SepPerm.sep_perm hL.1
    rw [hL.2] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨cfg_card k L, (thmB k L hp _ (InS_cfg k L hp)).mpr hL.1⟩
  · intro L1 h1 L2 h2 heq
    rw [SepPerm.mem_SepF] at h1 h2
    have hp1 := SepPerm.sep_perm h1.1
    rw [h1.2] at hp1
    have hp2 := SepPerm.sep_perm h2.1
    rw [h2.2] at hp2
    have key : ∀ t v : ℕ, L1[t]? = some v ↔ L2[t]? = some v := by
      intro t v
      have e : ∀ L : List ℕ, L.Perm (List.range (k+1)) →
          (L[t]? = some v ↔ InS (cfg k L) (2*v) (2*t)) := by
        intro L hL
        rw [InS_cfg k L hL]
        constructor
        · intro h; exact ⟨t, v, h, rfl, rfl⟩
        · rintro ⟨t', v', h, e1, e2⟩
          obtain rfl : t' = t := by omega
          obtain rfl : v' = v := by omega
          exact h
      rw [e L1 hp1, e L2 hp2, heq]
    apply List.ext_getElem?
    intro t
    cases h : L1[t]? with
    | none =>
      cases h' : L2[t]? with
      | none => rfl
      | some w => rw [← key] at h'; rw [h] at h'; cases h'
    | some w => rw [key] at h; exact h.symm
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hcard, hcon⟩ := hS
    obtain ⟨hev, hrow, hcol⟩ := tight_square k S hcon hcard
    have hcolimg : S.image (fun p => p.2.val / 2) = Finset.range (k+1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range]; have := p.2.isLt; omega
      · rw [Finset.card_range, Finset.card_image_of_injOn, hcard]
        intro p hp q hq h
        obtain ⟨x, hx⟩ := (hev p hp).2
        obtain ⟨y, hy⟩ := (hev q hq).2
        simp only at h
        exact hcol p hp q hq (Fin.ext (by omega))
    have hex : ∀ t, t < k+1 → ∃ p ∈ S, p.2.val = 2 * t := by
      intro t ht
      have : t ∈ S.image (fun p => p.2.val / 2) := by rw [hcolimg]; exact Finset.mem_range.mpr ht
      obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp this
      obtain ⟨y, hy⟩ := (hev p hp).2
      exact ⟨p, hp, by omega⟩
    let g : ℕ → ℕ := fun t => if h : t < k+1 then (Classical.choose (hex t h)).1.val / 2 else 0
    have hgS : ∀ t, t < k+1 → ∃ p ∈ S, p.1.val = 2 * g t ∧ p.2.val = 2 * t := by
      intro t ht
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hex t ht)
      refine ⟨_, h1, ?_, h2⟩
      obtain ⟨x, hx⟩ := (hev _ h1).1
      simp only [g, dif_pos ht]; omega
    have hguniq : ∀ p ∈ S, p.1.val = 2 * g (p.2.val / 2) := by
      intro p hp
      obtain ⟨y, hy⟩ := (hev p hp).2
      have ht : p.2.val / 2 < k+1 := by have := p.2.isLt; omega
      obtain ⟨q, hq, hq1, hq2⟩ := hgS _ ht
      have : q = p := hcol q hq p hp (Fin.ext (by omega))
      subst this; exact hq1
    set L := (List.range (k+1)).map g with hLdef
    have hLlen : L.length = k+1 := by simp [hLdef]
    have hLget : ∀ t, t < k+1 → L[t]? = some (g t) := by
      intro t ht; simp [hLdef, List.getElem?_map, List.getElem?_range ht]
    have hgk : ∀ t, t < k+1 → g t < k+1 := by
      intro t ht; obtain ⟨p, hp, h1, -⟩ := hgS t ht; have := p.1.isLt; omega
    have hginj : ∀ s t, s < k+1 → t < k+1 → g s = g t → s = t := by
      intro s t hs ht h
      obtain ⟨p, hp, p1, p2⟩ := hgS s hs
      obtain ⟨q, hq, q1, q2⟩ := hgS t ht
      have : p = q := hrow p hp q hq (Fin.ext (by omega))
      subst this; omega
    have hnd : L.Nodup := by
      rw [hLdef]; refine List.Nodup.map_on ?_ List.nodup_range
      intro s hs t ht h; exact hginj s t (List.mem_range.mp hs) (List.mem_range.mp ht) h
    have hperm : L.Perm (List.range (k+1)) := by
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      have hsub : L.toFinset ⊆ Finset.range (k+1) := by
        intro x hx
        rw [List.mem_toFinset, hLdef, List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact Finset.mem_range.mpr (hgk t (List.mem_range.mp ht))
      have heq : L.toFinset = Finset.range (k+1) := Finset.eq_of_subset_of_card_le hsub
        (by rw [List.toFinset_card_of_nodup hnd, hLlen, Finset.card_range])
      intro a
      rw [← List.mem_toFinset, heq, Finset.mem_range, List.mem_range]
    have hInS : ∀ i j, InS S i j ↔ ∃ t v, L[t]? = some v ∧ i = 2 * v ∧ j = 2 * t := by
      intro i j
      constructor
      · rintro ⟨hi, hj, h⟩
        have h1 := hguniq _ h
        obtain ⟨y, hy⟩ := (hev _ h).2
        simp only at h1 hy
        exact ⟨j / 2, g (j / 2), hLget _ (by omega), h1, by omega⟩
      · rintro ⟨t, v, htv, rfl, rfl⟩
        have ht : t < k+1 := by
          by_contra h; push Not at h; rw [List.getElem?_eq_none (by omega)] at htv; cases htv
        rw [hLget t ht] at htv
        have hv := Option.some.inj htv
        subst hv
        have := hgk t ht
        obtain ⟨p, hp, p1, p2⟩ := hgS t ht
        refine ⟨by omega, by omega, ?_⟩
        convert hp using 1
        exact (Prod.ext (Fin.ext p1) (Fin.ext p2)).symm
    have hLmem : L ∈ SepPerm.SepF (k+1) :=
      SepPerm.mem_SepF.mpr ⟨thmB_onlyif k L hperm S (fun i j h => (hInS i j).mp h) hcon, hLlen⟩
    refine ⟨L, hLmem, ?_⟩
    ext p
    rw [mem_iff_InS, mem_iff_InS, InS_cfg k L hperm, hInS]

/-! ## Specification hardening (audit follow-up) -/

/-- off-grid cells are never contaminated, so `Threat` reading `C` outside the grid is harmless -/
theorem contam_in_grid {n m : ℕ} (S : Finset (Fin n × Fin m)) {i j : ℕ} (h : Contam S i j) :
    i < n ∧ j < m := by
  have := h (fun a b => a < n ∧ b < m ∧ Contam S a b)
    (fun a b hab => ⟨(InS_bound hab).1, (InS_bound hab).2, InS_contam S hab⟩)
    (fun a b ha hb hT => ⟨ha, hb, contam_closed S a b ha hb
      (Threat_mono (fun _ _ hc => hc.2.2) hT)⟩)
  exact ⟨this.1, this.2.1⟩

theorem schroeder_pos (k : ℕ) : 0 < SepPerm.schroeder k := by
  induction k with
  | zero => rw [SepPerm.schroeder_zero]; omega
  | succ k ih => rw [SepPerm.schroeder_succ]; omega

theorem conj3_exists (k : ℕ) :
    ∃ S : Finset (Fin (2*k+1) × Fin (2*k+1)), Contaminating S ∧ S.card = k + 1 := by
  have hpos : 0 < ((Finset.univ : Finset (Finset (Fin (2*k+1) × Fin (2*k+1)))).filter
      (fun S => S.card = k + 1 ∧ Contaminating S)).card := by rw [conj3_count]; exact schroeder_pos k
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact ⟨S, hS.2, hS.1⟩

/-- optimal (minimum-cardinality) contaminating sets -/
def Optimal {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  Contaminating S ∧ ∀ T : Finset (Fin n × Fin m), Contaminating T → S.card ≤ T.card

/-- **Conjecture 3, single statement**: `α_{2k+1,2k+1} = r_k` (large Schröder numbers). -/
theorem conj3_alpha (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin (2*k+1) × Fin (2*k+1)))).filter
      (fun S => Optimal S)).card = SepPerm.schroeder k := by
  rw [← conj3_count k]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hmin⟩
    obtain ⟨T, hT, hTc⟩ := conj3_exists k
    have := hmin T hT
    have := conj3_lower k S hS
    exact ⟨by omega, hS⟩
  · rintro ⟨hc, hS⟩
    exact ⟨hS, fun T hT => by have := conj3_lower k T hT; omega⟩

end PCBox

#print axioms SepPerm.card_SepF
#print axioms PCBox.lower_bound
#print axioms PCBox.tight_square
#print axioms PCBox.thmB
#print axioms PCBox.conj3_lower
#print axioms PCBox.conj3_count
#print axioms PCBox.conj3_alpha
#print axioms PCBox.conj3_exists
#print axioms PCBox.contam_in_grid
