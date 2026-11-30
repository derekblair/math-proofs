import DenseMixedCycle
import RichPortFootprint

namespace StrongCliqueWeighted
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- The two terminal vertices, with a singleton represented once. -/
def wordAnchors (p : List V) : Finset V :=
  (p.head?.toList ++ p.getLast?.toList).toFinset

theorem mem_wordAnchors {p : List V} {a : V} :
    a ∈ wordAnchors p ↔ a ∈ p.head? ∨ a ∈ p.getLast? := by
  simp [wordAnchors]

theorem wordAnchors_card_le (p : List V) : (wordAnchors p).card ≤ 2 := by
  unfold wordAnchors
  have hs : (p.head?.toList ++ p.getLast?.toList).toFinset.card ≤
      (p.head?.toList ++ p.getLast?.toList).length := List.toFinset_card_le _
  apply hs.trans
  simp only [List.length_append]
  cases p.head? <;> cases p.getLast? <;> simp

theorem mem_of_mem_wordAnchors {p : List V} {a : V} (ha : a ∈ wordAnchors p) :
    a ∈ p := by
  rcases mem_wordAnchors.mp ha with ha | ha
  · cases p with
    | nil => simp at ha
    | cons x t =>
      have he : x = a := by simpa using ha
      simp [he]
  · have hp : p ≠ [] := by intro h; simp [h] at ha
    rw [List.getLast?_eq_some_getLast hp] at ha
    have he : p.getLast hp = a := by simpa using ha
    exact he ▸ List.getLast_mem hp

/-- Disjointness and no repeated block follow from global physical
non-repetition and nonempty block words. -/
theorem disjoint_word_pack (P : List (List V)) (hn : P.flatten.Nodup)
    (h0 : ∀ p ∈ P, p ≠ []) :
    P.Nodup ∧ (∀ p ∈ P, p.Nodup) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ a ∈ p, a ∉ q) := by
  induction P with
  | nil => simp
  | cons u t ih =>
    change (u++t.flatten).Nodup at hn
    obtain ⟨hu,ht,hut⟩ := List.nodup_append.mp hn
    obtain ⟨hnt,hNT,hDT⟩ := ih ht (fun p hp ↦ h0 p (List.mem_cons_of_mem _ hp))
    refine ⟨List.nodup_cons.mpr ⟨?_,hnt⟩,?_,?_⟩
    · intro he
      have hne := h0 u (by simp)
      exact hut (u.head hne) (List.head_mem hne) (u.head hne)
        (List.mem_flatten.mpr ⟨u,he,List.head_mem hne⟩) rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hu
      · exact hNT _ hp
    · intro p hp q hq hpq a ha hqa
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases List.mem_cons.mp hq with h | hq
        · exact hpq h.symm
        · exact hut a ha a (List.mem_flatten.mpr ⟨q,hq,hqa⟩) rfl
      · rcases List.mem_cons.mp hq with he | hqt
        · have haU : a ∈ u := he ▸ hqa
          exact hut a haU a (List.mem_flatten.mpr ⟨p,hp,ha⟩) rfl
        · exact hDT p hp q hqt hpq a ha hqa

theorem word_pack_vertex_sum (P : List (List V)) (hn : P.Nodup) :
    (∑ p ∈ P.toFinset, p.length) = P.flatten.length := by
  induction P with
  | nil => simp
  | cons p t ih =>
    obtain ⟨hpt,ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hpt),ih ht]
    simp

/-- Exact cycle completion on list input as produced by the pool
allocation lemmas. The two endpoints of each word are its anchors. -/
theorem cycle_from_dense_word_pack (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (D : ℕ)
    (hcap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (P : List (List V)) (hC : 4*D+3 ≤ P.length)
    (hA : ∀ p ∈ P, AnchoredBlock G.Adj S p)
    (hN : P.flatten.Nodup) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length = P.flatten.length := by
  classical
  obtain ⟨hPn,hwn,hwd⟩ := disjoint_word_pack P hN (fun p hp ↦ (hA p hp).1)
  let T := P.toFinset
  let B := T.image wordAnchors
  have hI : Set.InjOn wordAnchors (↑T : Set (List V)) := by
    intro p hp q hq he
    by_contra hne
    have hpP : p ∈ P := List.mem_toFinset.mp hp
    have hqP : q ∈ P := List.mem_toFinset.mp hq
    have h0 := (hA p hpP).1
    let a := p.head h0
    have ha : a ∈ wordAnchors p := mem_wordAnchors.mpr (Or.inl (by
      rw [List.head?_eq_some_head h0]; rfl))
    exact hwd p hpP q hqP hne a (List.head_mem h0) (mem_of_mem_wordAnchors (he ▸ ha))
  have hB : B.card = P.length := by
    change (T.image wordAnchors).card = _
    rw [Finset.card_image_of_injOn hI,List.toFinset_card_of_nodup hPn]
  let pword : Finset V → List V := fun U ↦
    if h : ∃ p ∈ T, wordAnchors p = U then Classical.choose h else []
  have hInv (U : Finset V) (hU : U ∈ B) :
      pword U ∈ T ∧ wordAnchors (pword U) = U := by
    have h : ∃ p ∈ T, wordAnchors p = U := Finset.mem_image.mp hU
    simpa only [pword,dif_pos h] using Classical.choose_spec h
  have hSub : ∀ U ∈ B, U ⊆ S := by
    intro U hU a ha
    have h := hInv U hU
    have hAS := hA (pword U) (List.mem_toFinset.mp h.1)
    rcases mem_wordAnchors.mp (h.2.symm ▸ ha) with hA' | hA'
    · exact hAS.2.2.1 a hA'
    · exact hAS.2.2.2 a hA'
  have hpne (U : Finset V) (hU : U ∈ B) (W : Finset V) (hW : W ∈ B)
      (hne : U ≠ W) : pword U ≠ pword W := by
    intro he
    exact hne ((hInv U hU).2.symm.trans ((congrArg wordAnchors he).trans (hInv W hW).2))
  have hDis : ∀ U ∈ B, ∀ W ∈ B, U ≠ W → Disjoint U W := by
    intro U hU W hW hne
    apply Finset.disjoint_left.mpr
    intro a hau haw
    exact hwd _ (List.mem_toFinset.mp (hInv U hU).1) _ (List.mem_toFinset.mp (hInv W hW).1)
      (hpne U hU W hW hne) a
      (mem_of_mem_wordAnchors ((hInv U hU).2.symm ▸ hau))
      (mem_of_mem_wordAnchors ((hInv W hW).2.symm ▸ haw))
  have hAW : ∀ U ∈ B, AnchoredBlock G.Adj U (pword U) := by
    intro U hU
    have h := hA (pword U) (List.mem_toFinset.mp (hInv U hU).1)
    refine ⟨h.1,h.2.1,?_,?_⟩
    · intro a ha
      exact (hInv U hU).2 ▸ mem_wordAnchors.mpr (Or.inl ha)
    · intro a ha
      exact (hInv U hU).2 ▸ mem_wordAnchors.mpr (Or.inr ha)
  obtain ⟨a,c,hc,hL⟩ := dense_anchor_cycle G S B hSub hDis D hcap
    (fun U hU ↦ (hInv U hU).2 ▸ wordAnchors_card_le (pword U)) (by omega)
    pword hAW (fun U hU ↦ hwn _ (List.mem_toFinset.mp (hInv U hU).1))
    (fun U hU W hW hne ↦ hwd _ (List.mem_toFinset.mp (hInv U hU).1)
      _ (List.mem_toFinset.mp (hInv W hW).1) (hpne U hU W hW hne))
  have hWL : ∀ p ∈ T, pword (wordAnchors p) = p := by
    intro p hp
    have hh := hInv _ (show wordAnchors p ∈ B from Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    exact hI hh.1 hp hh.2
  rw [show B = T.image wordAnchors by rfl,Finset.sum_image hI,
    Finset.sum_congr rfl (fun p hp ↦ congrArg List.length (hWL p hp)),
    word_pack_vertex_sum P hPn] at hL
  exact ⟨a,c,hc,hL⟩

#print axioms cycle_from_dense_word_pack
end StrongCliqueWeighted
