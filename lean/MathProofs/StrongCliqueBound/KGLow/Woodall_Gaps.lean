import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
  #2b-helper `KGLow.Woodall_Gaps`: Cyclic gap list on `Fin c`, telescoping sum `∑ g = c`,
  and cross-gap lower bounds for `q = 0`, `q = 1`, `q ≥ 2` (Step 5 of Lemma W2).
-/

namespace KGLow

section

/-- Clockwise cyclic distance from `x` to `y` in `Fin c` (`1 ≤ cycDist c x y ≤ c` for `x ≠ y`). -/
def cycDist (c : ℕ) (x y : Fin c) : ℕ :=
  if x.1 < y.1 then y.1 - x.1 else c + y.1 - x.1

def adjPairsAux {α : Type*} (x₀ : α) : α → List α → List (α × α)
  | prev, [] => [(prev, x₀)]
  | prev, y :: ys => (prev, y) :: adjPairsAux x₀ y ys

/-- Cyclic consecutive pairs `(i₀, i₁), ..., (i_{s-2}, i_{s-1}), (i_{s-1}, i₀)` for `2 ≤ L.length`. -/
def cycPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | x :: y :: ys => adjPairsAux x x (y :: ys)

private lemma adjPairsAux_map_fst {α : Type*} (x₀ : α) :
    ∀ (prev : α) (rest : List α), (adjPairsAux x₀ prev rest).map Prod.fst = prev :: rest
  | prev, [] => rfl
  | prev, y :: ys => by simp [adjPairsAux, adjPairsAux_map_fst x₀ y ys]

lemma cycPairs_map_fst {α : Type*} :
    ∀ {L : List α}, 2 ≤ L.length → (cycPairs L).map Prod.fst = L
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: ys, _ => adjPairsAux_map_fst x x (y :: ys)

private lemma adjPairsAux_map_snd {α : Type*} (x₀ : α) :
    ∀ (prev : α) (rest : List α), (adjPairsAux x₀ prev rest).map Prod.snd = rest ++ [x₀]
  | prev, [] => rfl
  | prev, y :: ys => by simp [adjPairsAux, adjPairsAux_map_snd x₀ y ys]

lemma cycPairs_map_snd {α : Type*} :
    ∀ {L : List α} (hL : 2 ≤ L.length),
      (cycPairs L).map Prod.snd = L.tail ++ [L.head (by intro h; simp [h] at hL)]
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: ys, _ => adjPairsAux_map_snd x x (y :: ys)

lemma cycPairs_nodup {α : Type*} {L : List α} (hL : 2 ≤ L.length) (hnd : L.Nodup) :
    (cycPairs L).Nodup := by
  have hm : ((cycPairs L).map Prod.fst).Nodup := by rwa [cycPairs_map_fst hL]
  exact List.Nodup.of_map Prod.fst hm

lemma cycPairs_ne_of_nodup {α : Type*} {L : List α} (hL : 2 ≤ L.length) (hnd : L.Nodup) :
    ∀ p ∈ cycPairs L, p.1 ≠ p.2 := by
  match L with
  | [] => simp at hL
  | [_] => simp at hL
  | x :: y :: ys =>
    have go : ∀ (prev : α) (rest : List α),
        (prev :: rest).Nodup → x ∉ prev :: rest →
        ∀ p ∈ adjPairsAux x prev rest, p.1 ≠ p.2 := by
      intro prev rest
      induction rest generalizing prev with
      | nil =>
        intro _ hnot p hp
        simp only [adjPairsAux, List.mem_singleton] at hp
        subst hp
        exact fun heq => by dsimp at heq; exact hnot (heq ▸ List.mem_singleton.mpr rfl)
      | cons z zs ih =>
        intro hnd' hnot p hp
        simp only [adjPairsAux, List.mem_cons] at hp
        have hnd_z : (z :: zs).Nodup := (List.nodup_cons.mp hnd').2
        have hprev_not : prev ∉ z :: zs := (List.nodup_cons.mp hnd').1
        rcases hp with rfl | hp'
        · exact fun heq => by dsimp at heq; exact hprev_not (heq ▸ List.mem_cons_self)
        · exact ih z hnd_z (fun hx => hnot (List.mem_cons_of_mem prev hx)) p hp'
    intro p hp
    simp only [cycPairs, adjPairsAux, List.mem_cons] at hp
    have hnd_y : (y :: ys).Nodup := (List.nodup_cons.mp hnd).2
    have hx_not : x ∉ y :: ys := (List.nodup_cons.mp hnd).1
    rcases hp with rfl | hp'
    · exact fun heq => by dsimp at heq; exact hx_not (heq ▸ List.mem_cons_self)
    · exact go y ys hnd_y hx_not p hp'

private lemma sum_cycDist_aux {c : ℕ} (x₀ : Fin c) :
    ∀ (prev : Fin c) (rest : List (Fin c)),
      x₀.1 ≤ prev.1 → (prev :: rest).IsChain (fun a b : Fin c => a.1 < b.1) →
      ((adjPairsAux x₀ prev rest).map fun p => cycDist c p.1 p.2).sum = c + x₀.1 - prev.1
  | prev, [], hle, _ => by
    simp only [adjPairsAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      cycDist]
    rw [ite_eq_right (by omega)]
  | prev, y :: ys, hle, hch => by
    have hpy : prev.1 < y.1 := (List.isChain_cons_cons.mp hch).1
    have hrest : (y :: ys).IsChain (fun a b : Fin c => a.1 < b.1) :=
      (List.isChain_cons_cons.mp hch).2
    have ih := sum_cycDist_aux x₀ y ys (by omega) hrest
    simp only [adjPairsAux, List.map_cons, List.sum_cons]
    rw [ih]
    have hd : cycDist c prev y = y.1 - prev.1 := by simp [cycDist, hpy]
    rw [hd]
    have hy_lt : y.1 < c := y.2
    omega

lemma sum_cycDist_cycPairs {c : ℕ} :
    ∀ {L : List (Fin c)}, 2 ≤ L.length → L.IsChain (fun a b : Fin c => a.1 < b.1) →
      ((cycPairs L).map fun p => cycDist c p.1 p.2).sum = c
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | x :: y :: ys, _, hch => by
    simpa [cycPairs, show c + x.1 - x.1 = c by omega] using sum_cycDist_aux x x (y :: ys) le_rfl hch

lemma mem_cycPairs_fst_iff {α : Type*} {L : List α} (hL : 2 ≤ L.length) (z : α) :
    z ∈ L → ∃ p ∈ cycPairs L, p.1 = z := by
  intro hz
  have hm : z ∈ (cycPairs L).map Prod.fst := by rwa [cycPairs_map_fst hL]
  exact List.mem_map.mp hm

lemma mem_cycPairs_snd_iff {α : Type*} {L : List α} (hL : 2 ≤ L.length) (z : α) :
    z ∈ L → ∃ p ∈ cycPairs L, p.2 = z := by
  intro hz
  have hm : z ∈ (cycPairs L).map Prod.snd := by
    rw [cycPairs_map_snd hL]
    cases L with
    | nil => simp at hL
    | cons a t =>
      simp only [List.tail_cons, List.head_cons, List.mem_append, List.mem_singleton]
      rcases List.mem_cons.mp hz with rfl | ht
      · exact Or.inr rfl
      · exact Or.inl ht
  exact List.mem_map.mp hm

private lemma cycPairs_countP_escape_eq {α : Type*} [DecidableEq α]
    (A : Finset α) {L : List α} (hL : 2 ≤ L.length) :
    (cycPairs L).countP (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A)) =
      (cycPairs L).countP (fun p => decide (p.1 ∉ A ∧ p.2 ∈ A)) := by
  let f : α → ℕ := fun z => if z ∈ A then 1 else 0
  have hfst : ((cycPairs L).map (fun p => f p.1)).sum = (L.map f).sum := by
    rw [show (fun p : α × α => f p.1) = f ∘ Prod.fst from rfl, ← List.map_map, cycPairs_map_fst hL]
  have hsnd : ((cycPairs L).map (fun p => f p.2)).sum = (L.map f).sum := by
    rw [show (fun p : α × α => f p.2) = f ∘ Prod.snd from rfl, ← List.map_map, cycPairs_map_snd hL]
    cases L with
    | nil => simp at hL
    | cons a t => simp [List.map_append, Nat.add_comm]
  have hdiff : ∀ ps : List (α × α),
      (ps.map (fun p => f p.1)).sum + ps.countP (fun p => decide (p.1 ∉ A ∧ p.2 ∈ A)) =
      (ps.map (fun p => f p.2)).sum + ps.countP (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A)) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A
      · have hd1 : decide (p.1 ∉ A ∧ p.2 ∈ A) = false := decide_eq_false (fun h => h.1 h1)
        have hd2 : decide (p.1 ∈ A ∧ p.2 ∉ A) = false := decide_eq_false (fun h => h.2 h2)
        have hf1 : f p.1 = 1 := ite_eq_left h1
        have hf2 : f p.2 = 1 := ite_eq_left h2
        rw [hd1, hd2, hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hd1 : decide (p.1 ∉ A ∧ p.2 ∈ A) = false := decide_eq_false (fun h => h.1 h1)
        have hd2 : decide (p.1 ∈ A ∧ p.2 ∉ A) = true := decide_eq_true ⟨h1, h2⟩
        have hf1 : f p.1 = 1 := ite_eq_left h1
        have hf2 : f p.2 = 0 := ite_eq_right h2
        rw [hd1, hd2, hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hd1 : decide (p.1 ∉ A ∧ p.2 ∈ A) = true := decide_eq_true ⟨h1, h2⟩
        have hd2 : decide (p.1 ∈ A ∧ p.2 ∉ A) = false := decide_eq_false (fun h => h.2 h2)
        have hf1 : f p.1 = 0 := ite_eq_right h1
        have hf2 : f p.2 = 1 := ite_eq_left h2
        rw [hd1, hd2, hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hd1 : decide (p.1 ∉ A ∧ p.2 ∈ A) = false := decide_eq_false (fun h => h2 h.2)
        have hd2 : decide (p.1 ∈ A ∧ p.2 ∉ A) = false := decide_eq_false (fun h => h1 h.1)
        have hf1 : f p.1 = 0 := ite_eq_right h1
        have hf2 : f p.2 = 0 := ite_eq_right h2
        rw [hd1, hd2, hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have htot := hdiff (cycPairs L)
  omega

private lemma adjPairsAux_iff_of_no_escape {α : Type*} [DecidableEq α]
    (A : Finset α) (x₀ : α) :
    ∀ (prev : α) (rest : List α),
      (∀ p ∈ adjPairsAux x₀ prev rest, p.1 ∈ A ↔ p.2 ∈ A) →
      ∀ z ∈ prev :: rest, (z ∈ A ↔ prev ∈ A)
  | prev, [], _, z, hz => by
    simp only [List.mem_singleton] at hz; subst hz; rfl
  | prev, y :: ys, hiff, z, hz => by
    have hpy : prev ∈ A ↔ y ∈ A := hiff (prev, y) (by simp [adjPairsAux])
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · have ih := adjPairsAux_iff_of_no_escape A x₀ y ys
        (fun p hp => hiff p (by simp [adjPairsAux, hp])) z hz'
      exact ih.trans hpy.symm

/-- Cross-gap count lower bound for `q = 0`, `q = 1`, and `q ≥ 2` unified. -/
lemma cycPairs_cross_count {c : ℕ} (A B : Finset (Fin c)) {L : List (Fin c)}
    (hL : 2 ≤ L.length) (hnd : L.Nodup) (hmem : ∀ z, z ∈ L ↔ z ∈ A ∪ B)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) :
    let cross := (cycPairs L).filter
      (fun p => decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))
    ((A ∩ B).card = 0 → 2 ≤ cross.length) ∧
    ((A ∩ B).card = 1 → 2 ≤ cross.length) ∧
    (2 ≤ (A ∩ B).card → (A ∩ B).card ≤ cross.length) := by
  intro cross
  have hG_nd : (cycPairs L).Nodup := cycPairs_nodup hL hnd
  have hcross_nd : cross.Nodup := hG_nd.filter _
  have hcross_card : cross.length = cross.toFinset.card :=
    (List.toFinset_card_of_nodup hcross_nd).symm
  have hmem_G : ∀ p ∈ cycPairs L, p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B := by
    intro p hp
    have hp1 : p.1 ∈ L := (cycPairs_map_fst hL) ▸ List.mem_map_of_mem hp
    have hp2 : p.2 ∈ L.tail ++ [L.head (by intro h; simp [h] at hL)] :=
      (cycPairs_map_snd hL) ▸ List.mem_map_of_mem hp
    have hp2' : p.2 ∈ L := by
      cases L with
      | nil => simp at hL
      | cons a t =>
        simp only [List.tail_cons, List.head_cons, List.mem_append, List.mem_singleton] at hp2
        rcases hp2 with ht | rfl
        · exact List.mem_cons_of_mem a ht
        · exact List.mem_cons_self
    exact ⟨(hmem p.1).mp hp1, (hmem p.2).mp hp2'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hq0
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hq0)
    have hbal := cycPairs_countP_escape_eq A hL
    have hpos : 1 ≤ (cycPairs L).countP (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A)) := by
      by_contra h0
      have hz1 : (cycPairs L).countP (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A)) = 0 := by omega
      have hz2 : (cycPairs L).countP (fun p => decide (p.1 ∉ A ∧ p.2 ∈ A)) = 0 := by omega
      rw [List.countP_eq_zero] at hz1 hz2
      have hiff : ∀ p ∈ cycPairs L, p.1 ∈ A ↔ p.2 ∈ A := fun p hp => by
        constructor <;> intro h <;> by_contra hc
        · exact hz1 p hp (decide_eq_true ⟨h, hc⟩)
        · exact hz2 p hp (decide_eq_true ⟨hc, h⟩)
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have haL : a ∈ L := (hmem a).mpr (Finset.mem_union_left B haA)
      have hbL : b ∈ L := (hmem b).mpr (Finset.mem_union_right A hbB)
      match L with
      | [] => simp at hL
      | [_] => simp at hL
      | x :: y :: ys =>
        have hax := adjPairsAux_iff_of_no_escape A x x (y :: ys) hiff a haL
        have hbx := adjPairsAux_iff_of_no_escape A x x (y :: ys) hiff b hbL
        have hbA : b ∈ A := hbx.mpr (hax.mp haA)
        exact Finset.disjoint_left.mp hdisj hbA hbB
    let pAB := (cycPairs L).filter (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A))
    let pBA := (cycPairs L).filter (fun p => decide (p.1 ∉ A ∧ p.2 ∈ A))
    have hAB_sub : pAB.toFinset ⊆ cross.toFinset := by
      intro p hp
      obtain ⟨hpG, hp12⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      rw [decide_eq_true_eq] at hp12
      have h2B : p.2 ∈ B := (Finset.mem_union.mp (hmem_G p hpG).2).resolve_left hp12.2
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpG, decide_eq_true (Or.inl ⟨hp12.1, h2B⟩)⟩)
    have hBA_sub : pBA.toFinset ⊆ cross.toFinset := by
      intro p hp
      obtain ⟨hpG, hp12⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      rw [decide_eq_true_eq] at hp12
      have h1B : p.1 ∈ B := (Finset.mem_union.mp (hmem_G p hpG).1).resolve_left hp12.1
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpG, decide_eq_true (Or.inr ⟨h1B, hp12.2⟩)⟩)
    have hdisj_p : Disjoint pAB.toFinset pBA.toFinset := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hp1)).2).1
      have h2 := (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hp2)).2).1
      exact h2 h1
    have hpAB_len : pAB.length = pAB.toFinset.card :=
      (List.toFinset_card_of_nodup (hG_nd.filter _)).symm
    have hpBA_len : pBA.length = pBA.toFinset.card :=
      (List.toFinset_card_of_nodup (hG_nd.filter _)).symm
    have hpAB_cnt : pAB.length = (cycPairs L).countP (fun p => decide (p.1 ∈ A ∧ p.2 ∉ A)) :=
      List.countP_eq_length_filter.symm
    have hpBA_cnt : pBA.length = (cycPairs L).countP (fun p => decide (p.1 ∉ A ∧ p.2 ∈ A)) :=
      List.countP_eq_length_filter.symm
    rw [hcross_card]
    calc 2 ≤ pAB.toFinset.card + pBA.toFinset.card := by omega
      _ = (pAB.toFinset ∪ pBA.toFinset).card := (Finset.card_union_of_disjoint hdisj_p).symm
      _ ≤ cross.toFinset.card := Finset.card_le_card (Finset.union_subset hAB_sub hBA_sub)
  · intro hq1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hq1
    have hzAB : z ∈ A ∩ B := hz ▸ Finset.mem_singleton_self z
    have hzL : z ∈ L := (hmem z).mpr (Finset.mem_union_left B (Finset.mem_inter.mp hzAB).1)
    obtain ⟨p1, hp1_mem, hp1_eq⟩ := mem_cycPairs_fst_iff hL z hzL
    obtain ⟨p2, hp2_mem, hp2_eq⟩ := mem_cycPairs_snd_iff hL z hzL
    have hp2_ne : p2.1 ≠ p2.2 := cycPairs_ne_of_nodup hL hnd p2 hp2_mem
    have hp12 : p1 ≠ p2 := fun h => by
      have h1 : p1.1 = p2.1 := congrArg Prod.fst h
      rw [hp1_eq, ← hp2_eq] at h1
      exact hp2_ne h1.symm
    have hp1_cross : p1 ∈ cross := by
      refine List.mem_filter.mpr ⟨hp1_mem, decide_eq_true ?_⟩
      rcases Finset.mem_union.mp (hmem_G p1 hp1_mem).2 with h2A | h2B
      · exact Or.inr ⟨hp1_eq ▸ (Finset.mem_inter.mp hzAB).2, h2A⟩
      · exact Or.inl ⟨hp1_eq ▸ (Finset.mem_inter.mp hzAB).1, h2B⟩
    have hp2_cross : p2 ∈ cross := by
      refine List.mem_filter.mpr ⟨hp2_mem, decide_eq_true ?_⟩
      rcases Finset.mem_union.mp (hmem_G p2 hp2_mem).1 with h1A | h1B
      · exact Or.inl ⟨h1A, hp2_eq ▸ (Finset.mem_inter.mp hzAB).2⟩
      · exact Or.inr ⟨h1B, hp2_eq ▸ (Finset.mem_inter.mp hzAB).1⟩
    have hsub : ({p1, p2} : Finset (Fin c × Fin c)) ⊆ cross.toFinset := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    rw [hcross_card]
    calc 2 = ({p1, p2} : Finset (Fin c × Fin c)).card := (Finset.card_pair hp12).symm
      _ ≤ cross.toFinset.card := Finset.card_le_card hsub
  · intro _
    let fPairs := (cycPairs L).filter (fun p => decide (p.1 ∈ A ∩ B))
    have hf_sub : fPairs.toFinset ⊆ cross.toFinset := by
      intro p hp
      obtain ⟨hpG, hp1⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      rw [decide_eq_true_eq] at hp1
      refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpG, decide_eq_true ?_⟩)
      rcases Finset.mem_union.mp (hmem_G p hpG).2 with h2A | h2B
      · exact Or.inr ⟨(Finset.mem_inter.mp hp1).2, h2A⟩
      · exact Or.inl ⟨(Finset.mem_inter.mp hp1).1, h2B⟩
    have hmap_eq : fPairs.map Prod.fst = L.filter (fun z => decide (z ∈ A ∩ B)) := by
      rw [show fPairs = (cycPairs L).filter ((fun z => decide (z ∈ A ∩ B)) ∘ Prod.fst) from rfl,
        ← List.filter_map, cycPairs_map_fst hL]
    have hL_fil_card : (L.filter (fun z => decide (z ∈ A ∩ B))).toFinset = A ∩ B := by
      ext z
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      intro hz
      exact (hmem z).mpr (Finset.mem_union_left B (Finset.mem_inter.mp hz).1)
    have hf_len : fPairs.length = (A ∩ B).card := by
      have h1 : fPairs.length = (L.filter (fun z => decide (z ∈ A ∩ B))).length := by
        rw [← List.length_map Prod.fst, hmap_eq]
      rw [h1, ← List.toFinset_card_of_nodup (hnd.filter _), hL_fil_card]
    have hf_card : fPairs.length = fPairs.toFinset.card :=
      (List.toFinset_card_of_nodup (hG_nd.filter _)).symm
    rw [hcross_card, ← hf_len, hf_card]
    exact Finset.card_le_card hf_sub

end

end KGLow
