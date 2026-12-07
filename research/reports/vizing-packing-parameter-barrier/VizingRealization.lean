import Mathlib

open Finset
open scoped BigOperators

namespace VizingRealization

noncomputable section

abbrev O (k : ℕ) := Fin (k-1) × Bool
abbrev L (k : ℕ) := Fin k ⊕ O k
abbrev C (k : ℕ) := L k × L k × O k
abbrev V (k : ℕ) := L k ⊕ C k
local instance (k : ℕ) : DecidableEq (V k) := Classical.decEq _

def leaves {k : ℕ} : V k → Finset (L k)
  | .inl x => {x}
  | .inr (x,y,o) => {x,y,Sum.inr o}

def near {k : ℕ} : V k → V k → Prop
  | d, .inl x => x ∈ leaves d
  | .inl x, .inr (a,b,o) => x ∈ ({a,b,Sum.inr o} : Finset (L k))
  | .inr _, .inr _ => True

instance {k} : DecidableRel (@near k) := fun a b => by
  cases a <;> cases b <;> simp only [near, leaves] <;> infer_instance

def dominates {k} (D : Finset (V k)) : Prop :=
  ∀ v : V k, ∃ d ∈ D, near d v

def special {k} : Finset (V k) :=
  univ.image (fun i : Fin k => Sum.inl (Sum.inl i))

theorem special_card (k : ℕ) : (special (k:=k)).card = k := by
  unfold special
  rw [card_image_of_injective]
  · simp
  · intro a b h
    exact Sum.inl.inj (Sum.inl.inj h)

theorem leaf_card_le (k : ℕ) (v : V k) : (leaves v).card ≤ 3 := by
  cases v with
  | inl x => simp [leaves]
  | inr c =>
    rcases c with ⟨a,b,o⟩
    simp only [leaves]
    exact (card_insert_le _ _).trans (by
      have h := card_insert_le b ({Sum.inr o} : Finset (L k))
      simp at h
      omega)

theorem gamma_lower {k : ℕ} (hk : 3 ≤ k) (D : Finset (V k)) (h : dominates D) :
    k ≤ D.card := by
  have hsub : (univ : Finset (L k)) ⊆ D.biUnion leaves := by
    intro x _
    obtain ⟨d, hd, hx⟩ := h (Sum.inl x)
    exact mem_biUnion.mpr ⟨d,hd,hx⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hsum : (∑ d ∈ D, (leaves d).card) ≤ 3*D.card := by
    calc
      _ ≤ ∑ _d ∈ D, 3 := sum_le_sum (fun d _ => leaf_card_le k d)
      _ = _ := by simp [Nat.mul_comm]
  have hc2 : (univ : Finset (L k)).card = k+2*(k-1) := by simp [L,O,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
  rw [hc2] at hc
  omega

def selectedCenter {k : ℕ} (i : Fin (k-1)) : V k :=
  Sum.inr (Sum.inl ⟨i.val, by omega⟩, Sum.inr (i,false), (i,true))

def selected {k : ℕ} (hk : 3 ≤ k) : Finset (V k) :=
  insert (Sum.inl (Sum.inl (⟨k-1, by omega⟩ : Fin k)))
    (univ.image selectedCenter)

theorem gamma_upper {k : ℕ} (hk : 3 ≤ k) :
    ∃ D : Finset (V k), D.card ≤ k ∧ dominates D := by
  refine ⟨selected hk, ?_, ?_⟩
  · unfold selected
    have h := card_insert_le (Sum.inl (Sum.inl (⟨k-1, by omega⟩ : Fin k))) (univ.image selectedCenter)
    have hi : (univ.image (@selectedCenter k)).card ≤ k-1 := by
      exact card_image_le.trans (by simp)
    omega
  · intro v
    cases v with
    | inl v =>
      cases v with
      | inl i =>
        by_cases hi : i.val < k-1
        · let j : Fin (k-1) := ⟨i.val,hi⟩
          refine ⟨selectedCenter j, ?_, ?_⟩
          · exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
          · simp [near, selectedCenter, leaves, j]
        · have he : i = (⟨k-1, by omega⟩ : Fin k) := Fin.ext (by change i.val = k-1; omega)
          rw [he]
          exact ⟨Sum.inl (Sum.inl ⟨k-1,by omega⟩), mem_insert_self _ _, by simp [near,leaves]⟩
      | inr o =>
        rcases o with ⟨j,b⟩
        refine ⟨selectedCenter j, mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩), ?_⟩
        cases b <;> simp [near,selectedCenter,leaves]
    | inr c =>
      let j : Fin (k-1) := ⟨0,by omega⟩
      exact ⟨selectedCenter j, mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩), trivial⟩

def center {k : ℕ} (a b : L k) (o : O k) : V k := Sum.inr (a,b,o)

theorem all_near_pair {k : ℕ} (hk : 3 ≤ k) (v w : V k) :
    ∃ c : V k, near c v ∧ near c w := by
  let o : O k := (⟨0,by omega⟩,false)
  let a : L k := Sum.inr o
  cases v <;> cases w <;> simp only [near]
  · rename_i x y
    exact ⟨center x y o, by simp [center,leaves], by simp [center,leaves]⟩
  · rename_i x c
    exact ⟨center x a o, by simp [center,near,leaves], trivial⟩
  · rename_i c y
    exact ⟨center y a o, trivial, by simp [center,near,leaves]⟩
  · exact ⟨center a a o,trivial,trivial⟩

theorem common_triple {k : ℕ} (hk : 3 ≤ k) (v w z : V k)
    (hv : v ∉ special) : ∃ c : V k, near c v ∧ near c w ∧ near c z := by
  let o : O k := (⟨0,by omega⟩,false)
  let a : L k := Sum.inr o
  cases v with
  | inl l =>
    cases l with
    | inl i =>
      exact False.elim (hv (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    | inr o' =>
      cases w <;> cases z
      · rename_i x y
        exact ⟨center x y o', by simp [center,near,leaves], by simp [center,near,leaves], by simp [center,near,leaves]⟩
      · rename_i x c
        exact ⟨center x a o', by simp [center,near,leaves], by simp [center,near,leaves], trivial⟩
      · rename_i c y
        exact ⟨center y a o', by simp [center,near,leaves], trivial, by simp [center,near,leaves]⟩
      · exact ⟨center a a o', by simp [center,near,leaves], trivial,trivial⟩
  | inr c =>
    cases w <;> cases z
    · rename_i x y
      exact ⟨center x y o,trivial, by simp [center,near,leaves], by simp [center,near,leaves]⟩
    · rename_i x c'
      exact ⟨center x a o,trivial,by simp [center,near,leaves],trivial⟩
    · rename_i c' y
      exact ⟨center y a o,trivial,trivial,by simp [center,near,leaves]⟩
    · exact ⟨center a a o,trivial,trivial,trivial⟩

def packing {k : ℕ} (q : ℕ) (w : V k → ℕ) : Prop :=
  ∀ c : V k, ∑ v ∈ univ.filter (near c), w v ≤ q


theorem near_refl {k} (v : V k) : near v v := by
  cases v <;> simp [near,leaves]

theorem near_symm {k} (v w : V k) : near v w ↔ near w v := by
  cases v <;> cases w <;> simp [near,leaves,eq_comm]

theorem pair_weight {k} (hk : 3 ≤ k) {q : ℕ} {w : V k → ℕ} (h : packing q w)
    {v u : V k} (hne : v ≠ u) : w v+w u ≤ q := by
  obtain ⟨c,hv,hu⟩ := all_near_pair hk v u
  have hsub : ({v,u} : Finset (V k)) ⊆ univ.filter (near c) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [hv,hu]
  have hle := (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => Nat.zero_le (w a))).trans (h c)
  simpa [Finset.sum_insert,hne] using hle

theorem triple_weight {k} (hk : 3 ≤ k) {q : ℕ} {w : V k → ℕ} (h : packing q w)
    {v u z : V k} (hv : v ∉ special) (hvu : v ≠ u) (hvz : v ≠ z) (huz : u ≠ z) :
    w v+w u+w z ≤ q := by
  obtain ⟨c,h1,h2,h3⟩ := common_triple hk v u z hv
  have hsub : ({v,u,z} : Finset (V k)) ⊆ univ.filter (near c) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [h1,h2,h3]
  have hle := (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => Nat.zero_le (w a))).trans (h c)
  simpa [Finset.sum_insert,hvu,hvz,huz,Nat.add_assoc] using hle

theorem vertex_weight {k} {q : ℕ} {w : V k → ℕ} (h : packing q w) (v : V k) : w v ≤ q := by
  have hs : ({v} : Finset (V k)) ⊆ univ.filter (near v) := by
    intro u hu
    simp only [mem_singleton] at hu
    subst u
    simp [near_refl]
  have hle := (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => Nat.zero_le (w a))).trans (h v)
  simpa using hle

theorem packing_one_upper {k} (hk : 3 ≤ k) (w : V k → ℕ) (h : packing 1 w) :
    (∑ v, w v) ≤ 1 := by
  by_cases hpos : ∃ v, 0 < w v
  · obtain ⟨v,hv⟩ := hpos
    have hz (u : V k) (hvu : u ≠ v) : w u=0 := by
      have hh := pair_weight hk h hvu
      omega
    rw [Finset.sum_eq_single v]
    · exact vertex_weight h v
    · intro b _ hb
      exact hz b hb
    · simp
  · have hz (v : V k) : w v=0 := by
      have := not_exists.mp hpos v
      omega
    simp [hz]

theorem packing_two_upper {k} (hk : 3 ≤ k) (w : V k → ℕ) (h : packing 2 w) :
    (∑ v, w v) ≤ k := by
  by_cases hbig : ∃ v, 2 ≤ w v
  · obtain ⟨v,hv⟩ := hbig
    have hz (u : V k) (hvu : u ≠ v) : w u=0 := by
      have hh := pair_weight hk h hvu
      omega
    rw [Finset.sum_eq_single v]
    · exact (vertex_weight h v).trans (by omega)
    · intro b _ hb
      exact hz b hb
    · simp
  · let S := univ.filter (fun v : V k => 0 < w v)
    have hsum : (∑ v, w v) = S.card := by
      calc
        _ = ∑ v ∈ S, w v := by
          symm
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hp : 0 < w v <;> simp [hp] <;> omega
        _ = ∑ _v ∈ S, 1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hp : 0 < w v := (mem_filter.mp hv).2
          have hb := not_exists.mp hbig v
          omega
        _ = S.card := by simp
    rw [hsum]
    by_cases hs : S ⊆ special
    · simpa [special_card] using card_le_card hs
    · by_contra hlt
      obtain ⟨v,hv,hvn⟩ := not_subset.mp hs
      have hcard : 2 ≤ (S.erase v).card := by
        rw [card_erase_of_mem hv]
        omega
      obtain ⟨u,hu⟩ : (S.erase v).Nonempty := by
        rw [← card_pos]
        omega
      have hcard2 : 0 < ((S.erase v).erase u).card := by
        rw [card_erase_of_mem hu]
        omega
      obtain ⟨z,hz⟩ := card_pos.mp hcard2
      have huS := (mem_erase.mp hu).2
      have hzS := (mem_erase.mp (mem_erase.mp hz).2).2
      have hposv : 0<w v := (mem_filter.mp hv).2
      have hposu : 0<w u := (mem_filter.mp huS).2
      have hposz : 0<w z := (mem_filter.mp hzS).2
      have hh := triple_weight hk h hvn
        (Ne.symm (mem_erase.mp hu).1) (Ne.symm (mem_erase.mp (mem_erase.mp hz).2).1)
        (Ne.symm (mem_erase.mp hz).1)
      omega

def indicatorSpecial {k} (v : V k) : ℕ := if v ∈ special then 1 else 0
theorem special_sum (k) : (∑ v : V k, indicatorSpecial v) = k := by
  unfold indicatorSpecial
  rw [← Finset.sum_filter]
  simp [special_card]

theorem special_indicator_packing {k} : packing 2 (@indicatorSpecial k) := by
  intro c
  have hsum : (∑ v ∈ univ.filter (near c), indicatorSpecial v) =
      ((univ.filter (near c)).filter (fun v => v ∈ special)).card := by
    unfold indicatorSpecial
    rw [← Finset.sum_filter]
    simp
  rw [hsum]
  cases c with
  | inl x =>
    have hs : ((univ.filter (near (Sum.inl x : V k))).filter (fun v => v ∈ special)) ⊆ {Sum.inl x} := by
      intro v hv
      have hn := (mem_filter.mp (mem_filter.mp hv).1).2
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).2
      simpa [near,leaves,eq_comm] using hn
    exact (card_le_card hs).trans (by simp)
  | inr c =>
    rcases c with ⟨a,b,o⟩
    have hs : ((univ.filter (near (Sum.inr (a,b,o) : V k))).filter (fun v => v ∈ special)) ⊆
        {Sum.inl a,Sum.inl b} := by
      intro v hv
      have hn := (mem_filter.mp (mem_filter.mp hv).1).2
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).2
      simpa [near,leaves,eq_comm] using hn
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

theorem packing_one_witness {k} (hk : 3 ≤ k) : ∃ w : V k → ℕ, packing 1 w ∧ (∑ v,w v)=1 := by
  let a : V k := Sum.inl (Sum.inl ⟨0,by omega⟩)
  let w : V k → ℕ := fun v => if v=a then 1 else 0
  refine ⟨w,?_,?_⟩
  · intro c
    by_cases h : near c a <;> simp [w,h]
  · simp [w]

theorem realizes_barrier (k : ℕ) (hk : 3 ≤ k) :
  (∃ D : Finset (V k), D.card=k ∧ dominates D) ∧
  (∀ D : Finset (V k), dominates D → k≤D.card) ∧
  (∃ w : V k → ℕ, packing 1 w ∧ (∑ v,w v)=1) ∧
  (∀ w : V k → ℕ, packing 1 w → (∑ v,w v)≤1) ∧
  (∃ w : V k → ℕ, packing 2 w ∧ (∑ v,w v)=k) ∧
  (∀ w : V k → ℕ, packing 2 w → (∑ v,w v)≤k) := by
  obtain ⟨D,hd,hD⟩ := gamma_upper hk
  have he := le_antisymm hd (gamma_lower hk D hD)
  exact ⟨⟨D,he,hD⟩,gamma_lower hk,packing_one_witness hk,packing_one_upper hk,
    ⟨indicatorSpecial,special_indicator_packing,special_sum k⟩,packing_two_upper hk⟩


def graph (k : ℕ) : SimpleGraph (V k) where
  Adj v w := v ≠ w ∧ near v w
  symm := by
    constructor
    intro v w h
    exact ⟨Ne.symm h.1,(near_symm v w).mp h.2⟩
  loopless := by
    constructor
    intro v h
    exact h.1 rfl

theorem near_iff_closed {k} (v w : V k) :
    near v w ↔ v=w ∨ (graph k).Adj v w := by
  by_cases he : v=w
  · subst w
    simp [near_refl]
  · simp [he,graph]

#print axioms realizes_barrier
#print axioms near_iff_closed

end
end VizingRealization
