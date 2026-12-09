module

public import K4D12.L7P6
public import K4D12.L7AH

/-!
  `K4D12.L7Gen`: **Lemma 7A** transported from the `Fin 7` normal forms (`p6_fin7`, `ah_fin7`)
  to an arbitrary 7-vertex graph (native, Neon review pending).
-/

namespace K4D12

open SimpleGraph

@[expose] public section

lemma equiv_step {W : Type*} [DecidableEq W] (e : W ≃ Fin 7) (x : W) (k : Fin 7) :
    ∃ e' : W ≃ Fin 7, e' x = k ∧ ∀ y, e y ≠ k → e y ≠ e x → e' y = e y := by
  refine ⟨e.trans (Equiv.swap (e x) k), by simp, fun y h1 h2 => ?_⟩
  simp only [Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne h2 h1

private lemma exists_equiv_two {W : Type*} [Fintype W] [DecidableEq W]
    (hn : Fintype.card W = 7) {a b : W} (hab : a ≠ b) :
    ∃ e : W ≃ Fin 7, e a = 0 ∧ e b = 1 := by
  obtain ⟨e1, h1a, -⟩ := equiv_step (Fintype.equivFinOfCardEq hn) a 0
  obtain ⟨e2, h2b, h2⟩ := equiv_step e1 b 1
  refine ⟨e2, ?_, h2b⟩
  rw [h2 a (by rw [h1a]; decide) (fun h => hab (e1.injective h)), h1a]

lemma exists_equiv_four {W : Type*} [Fintype W] [DecidableEq W]
    (hn : Fintype.card W = 7) {s0 s1 s2 s3 : W}
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h03 : s0 ≠ s3) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    ∃ e : W ≃ Fin 7, e s0 = 0 ∧ e s1 = 1 ∧ e s2 = 2 ∧ e s3 = 3 := by
  obtain ⟨e1, h1a, -⟩ := equiv_step (Fintype.equivFinOfCardEq hn) s0 0
  obtain ⟨e2, h2b, h2⟩ := equiv_step e1 s1 1
  have h2a : e2 s0 = 0 := by rw [h2 s0 (by rw [h1a]; decide) (fun h => h01 (e1.injective h)), h1a]
  obtain ⟨e3, h3c, h3⟩ := equiv_step e2 s2 2
  have h3a : e3 s0 = 0 := by rw [h3 s0 (by rw [h2a]; decide) (fun h => h02 (e2.injective h)), h2a]
  have h3b : e3 s1 = 1 := by rw [h3 s1 (by rw [h2b]; decide) (fun h => h12 (e2.injective h)), h2b]
  obtain ⟨e4, h4d, h4⟩ := equiv_step e3 s3 3
  refine ⟨e4, ?_, ?_, ?_, h4d⟩
  · rw [h4 s0 (by rw [h3a]; decide) (fun h => h03 (e3.injective h)), h3a]
  · rw [h4 s1 (by rw [h3b]; decide) (fun h => h13 (e3.injective h)), h3b]
  · rw [h4 s2 (by rw [h3c]; decide) (fun h => h23 (e3.injective h)), h3c]

/-- The pulled-back graph on `Fin 7`. -/
abbrev pull {W : Type*} (J : SimpleGraph W) (e : W ≃ Fin 7) : SimpleGraph (Fin 7) :=
  J.comap e.symm

instance pullDec {W : Type*} (J : SimpleGraph W) [DecidableRel J.Adj] (e : W ≃ Fin 7) :
    DecidableRel (pull J e).Adj :=
  fun i j => inferInstanceAs (Decidable (J.Adj (e.symm i) (e.symm j)))

lemma pull_card {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (e : W ≃ Fin 7) :
    (pull J e).edgeFinset.card = J.edgeFinset.card := by
  have := (SimpleGraph.Iso.comap e.symm J).card_edgeFinset_eq
  convert this

lemma pull_path {W : Type*} (J : SimpleGraph W) (e : W ≃ Fin 7) {P : List (Fin 7)}
    {n : ℕ} {i j : Fin 7} (hlen : P.length = n) (hnd : P.Nodup) (hch : P.IsChain (pull J e).Adj)
    (hhd : P.head? = some i) (hlast : P.getLast? = some j) :
    (P.map e.symm).length = n ∧ (P.map e.symm).Nodup ∧ (P.map e.symm).IsChain J.Adj ∧
      (P.map e.symm).head? = some (e.symm i) ∧ (P.map e.symm).getLast? = some (e.symm j) := by
  refine ⟨by simp [hlen], hnd.map e.symm.injective, ?_, ?_, ?_⟩
  · rw [List.isChain_map]; exact hch
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlast]; rfl

/-- **Lemma 7A (P6).** In a graph `J` on 7 vertices with `≥ 16` edges, two distinct vertices `a, b`
such that `a` has a neighbour other than `b` and `b` has a neighbour other than `a` are joined by a
path on exactly six vertices. -/
theorem lemma7A_P6 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W = 7) (hE : 16 ≤ J.edgeFinset.card) {a b : W} (hab : a ≠ b)
    (ha : ∃ x, x ≠ b ∧ J.Adj a x) (hb : ∃ x, x ≠ a ∧ J.Adj b x) :
    ∃ P : List W, P.length = 6 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some a ∧ P.getLast? = some b := by
  obtain ⟨e, hea, heb⟩ := exists_equiv_two hn hab
  have hsa : e.symm 0 = a := by rw [← hea]; simp
  have hsb : e.symm 1 = b := by rw [← heb]; simp
  obtain ⟨xa, hxa, hxaa⟩ := ha
  obtain ⟨xb, hxb, hxbb⟩ := hb
  obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := p6_fin7 (pull J e) (by rw [pull_card]; exact hE)
    ⟨e xa, fun h => hxa (e.injective (h.trans heb.symm)), by
      change J.Adj (e.symm 0) (e.symm (e xa)); rw [hsa]; simpa using hxaa⟩
    ⟨e xb, fun h => hxb (e.injective (h.trans hea.symm)), by
      change J.Adj (e.symm 1) (e.symm (e xb)); rw [hsb]; simpa using hxbb⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := pull_path J e hlen hnd hch hhd hlast
  exact ⟨P.map e.symm, h1, h2, h3, hsa ▸ h4, hsb ▸ h5⟩

/-- **Lemma 7A (AH).** In a graph `J` on 7 vertices with `≥ 16` edges and minimum degree `≥ 2`,
every set `B` of `≥ 4` vertices contains two distinct vertices joined by a Hamilton path. -/
theorem lemma7A_AH {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W = 7) (hE : 16 ≤ J.edgeFinset.card)
    (hδ : ∀ v : W, ∃ x y, x ≠ y ∧ J.Adj v x ∧ J.Adj v y)
    (B : Finset W) (hB : 4 ≤ B.card) :
    ∃ s ∈ B, ∃ t ∈ B, s ≠ t ∧ ∃ P : List W, P.length = 7 ∧ P.Nodup ∧ P.IsChain J.Adj ∧
      P.head? = some s ∧ P.getLast? = some t := by
  obtain ⟨s0, hs0⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : 3 ≤ (B.erase s0).card := by rw [Finset.card_erase_of_mem hs0]; omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨s1, s2, s3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hT3
  have hm : ∀ x ∈ ({s1, s2, s3} : Finset W), x ∈ B ∧ x ≠ s0 := fun x hx =>
    ⟨Finset.mem_of_mem_erase (hTsub hx), Finset.ne_of_mem_erase (hTsub hx)⟩
  have hs1 := hm s1 (by simp)
  have hs2 := hm s2 (by simp)
  have hs3 := hm s3 (by simp)
  obtain ⟨e, he0, he1, he2, he3⟩ := exists_equiv_four hn (Ne.symm hs1.2) (Ne.symm hs2.2)
    (Ne.symm hs3.2) h12 h13 h23
  obtain ⟨s, t, hs4, ht4, hst, P, hlen, hnd, hch, hhd, hlast⟩ :=
    ah_fin7 (pull J e) (by rw [pull_card]; exact hE) (fun v => by
      obtain ⟨x, y, hxy, hx, hy⟩ := hδ (e.symm v)
      exact ⟨e x, e y, fun h => hxy (e.injective h), by
        change J.Adj (e.symm v) (e.symm (e x)); simpa using hx, by
        change J.Adj (e.symm v) (e.symm (e y)); simpa using hy⟩)
  have hmemB : ∀ u : Fin 7, u.val < 4 → e.symm u ∈ B := by
    intro u hu
    have hs : ∀ (x : W) (k : Fin 7), e x = k → e.symm k = x := fun x k h => by rw [← h]; simp
    rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3) with h | h | h | h
    · rw [show u = 0 from Fin.ext h, hs s0 0 he0]; exact hs0
    · rw [show u = 1 from Fin.ext h, hs s1 1 he1]; exact hs1.1
    · rw [show u = 2 from Fin.ext h, hs s2 2 he2]; exact hs2.1
    · rw [show u = 3 from Fin.ext h, hs s3 3 he3]; exact hs3.1
  obtain ⟨h1, h2, h3', h4, h5⟩ := pull_path J e hlen hnd hch hhd hlast
  exact ⟨e.symm s, hmemB s hs4, e.symm t, hmemB t ht4, fun h => hst (e.symm.injective h),
    P.map e.symm, h1, h2, h3', h4, h5⟩

/-- Normal form: on `Fin 7`, if `0` has at most one neighbour then `16 ≤ |E(J)|` forces `J.Adj 1 2`. -/
theorem pend_fin7 (J : SimpleGraph (Fin 7)) [DecidableRel J.Adj] (hE : 16 ≤ J.edgeFinset.card)
    (h1 : ∀ x y, x ≠ y → J.Adj 0 x → ¬ J.Adj 0 y) (h12 : ¬ J.Adj 1 2) : False := by
  by_cases a1 : J.Adj 0 1
  · exact absurd hE (miss6 J 0 2 0 3 0 4 0 5 0 6 1 2 (by decide) (h1 1 2 (by decide) a1) (h1 1 3 (by decide) a1) (h1 1 4 (by decide) a1) (h1 1 5 (by decide) a1) (h1 1 6 (by decide) a1) h12)
  · by_cases a2 : J.Adj 0 2
    · exact absurd hE (miss6 J 0 1 0 3 0 4 0 5 0 6 1 2 (by decide) (h1 2 1 (by decide) a2) (h1 2 3 (by decide) a2) (h1 2 4 (by decide) a2) (h1 2 5 (by decide) a2) (h1 2 6 (by decide) a2) h12)
    · by_cases a3 : J.Adj 0 3
      · exact absurd hE (miss6 J 0 1 0 2 0 4 0 5 0 6 1 2 (by decide) (h1 3 1 (by decide) a3) (h1 3 2 (by decide) a3) (h1 3 4 (by decide) a3) (h1 3 5 (by decide) a3) (h1 3 6 (by decide) a3) h12)
      · by_cases a4 : J.Adj 0 4
        · exact absurd hE (miss6 J 0 1 0 2 0 3 0 5 0 6 1 2 (by decide) (h1 4 1 (by decide) a4) (h1 4 2 (by decide) a4) (h1 4 3 (by decide) a4) (h1 4 5 (by decide) a4) (h1 4 6 (by decide) a4) h12)
        · by_cases a5 : J.Adj 0 5
          · exact absurd hE (miss6 J 0 1 0 2 0 3 0 4 0 6 1 2 (by decide) (h1 5 1 (by decide) a5) (h1 5 2 (by decide) a5) (h1 5 3 (by decide) a5) (h1 5 4 (by decide) a5) (h1 5 6 (by decide) a5) h12)
          · by_cases a6 : J.Adj 0 6
            · exact absurd hE (miss6 J 0 1 0 2 0 3 0 4 0 5 1 2 (by decide) (h1 6 1 (by decide) a6) (h1 6 2 (by decide) a6) (h1 6 3 (by decide) a6) (h1 6 4 (by decide) a6) (h1 6 5 (by decide) a6) h12)
            · exact absurd hE (miss6 J 0 1 0 2 0 3 0 4 0 5 1 2 (by decide) a1 a2 a3 a4 a5 h12)

/-- **Cover lemma.** In a graph on 7 vertices with `≥ 16` edges, every vertex cover has `≥ 4`
vertices (four pairwise non-adjacent vertices would leave six non-edges). -/
theorem cover_ge_four {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : Fintype.card W = 7) (hE : 16 ≤ H.edgeFinset.card) (D : Finset W)
    (hD : ∀ a b, H.Adj a b → a ∈ D ∨ b ∈ D) : 4 ≤ D.card := by
  by_contra hlt
  have hc : 4 ≤ Dᶜ.card := by rw [Finset.card_compl, hn]; omega
  obtain ⟨s0, hs0⟩ : Dᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : 3 ≤ (Dᶜ.erase s0).card := by rw [Finset.card_erase_of_mem hs0]; omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨s1, s2, s3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hT3
  have hm : ∀ x ∈ ({s1, s2, s3} : Finset W), x ∉ D ∧ x ≠ s0 := fun x hx =>
    ⟨Finset.mem_compl.mp (Finset.mem_of_mem_erase (hTsub hx)), Finset.ne_of_mem_erase (hTsub hx)⟩
  have hs1 := hm s1 (by simp)
  have hs2 := hm s2 (by simp)
  have hs3 := hm s3 (by simp)
  have hs0' : s0 ∉ D := Finset.mem_compl.mp hs0
  obtain ⟨e, he0, he1, he2, he3⟩ := exists_equiv_four hn (Ne.symm hs1.2) (Ne.symm hs2.2)
    (Ne.symm hs3.2) h12 h13 h23
  have hs : ∀ (x : W) (k : Fin 7), e x = k → e.symm k = x := fun x k h => by rw [← h]; simp
  have hna : ∀ x y : W, x ∉ D → y ∉ D → ¬ H.Adj x y := fun x y hx hy h => by
    rcases hD x y h with h' | h'
    · exact hx h'
    · exact hy h'
  have key : ∀ (i j : Fin 7) (x y : W), e x = i → e y = j → x ∉ D → y ∉ D → ¬ (pull H e).Adj i j :=
    fun i j x y hi hj hx hy h => by
      change H.Adj (e.symm i) (e.symm j) at h
      rw [hs x i hi, hs y j hj] at h
      exact hna x y hx hy h
  exact miss6 (pull H e) 0 1 0 2 0 3 1 2 1 3 2 3 (by decide)
    (key 0 1 s0 s1 he0 he1 hs0' hs1.1) (key 0 2 s0 s2 he0 he2 hs0' hs2.1)
    (key 0 3 s0 s3 he0 he3 hs0' hs3.1) (key 1 2 s1 s2 he1 he2 hs1.1 hs2.1)
    (key 1 3 s1 s3 he1 he3 hs1.1 hs3.1) (key 2 3 s2 s3 he2 he3 hs2.1 hs3.1)
    (by rw [pull_card]; exact hE)

private lemma exists_equiv_three {W : Type*} [Fintype W] [DecidableEq W]
    (hn : Fintype.card W = 7) {s0 s1 s2 : W} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    ∃ e : W ≃ Fin 7, e s0 = 0 ∧ e s1 = 1 ∧ e s2 = 2 := by
  obtain ⟨e1, h1a, -⟩ := equiv_step (Fintype.equivFinOfCardEq hn) s0 0
  obtain ⟨e2, h2b, h2⟩ := equiv_step e1 s1 1
  have h2a : e2 s0 = 0 := by rw [h2 s0 (by rw [h1a]; decide) (fun h => h01 (e1.injective h)), h1a]
  obtain ⟨e3, h3c, h3⟩ := equiv_step e2 s2 2
  refine ⟨e3, ?_, ?_, h3c⟩
  · rw [h3 s0 (by rw [h2a]; decide) (fun h => h02 (e2.injective h)), h2a]
  · rw [h3 s1 (by rw [h2b]; decide) (fun h => h12 (e2.injective h)), h2b]

/-- **Pendant lemma.** In a graph on 7 vertices with `≥ 16` edges, if `v` has at most one
neighbour then the other six vertices are pairwise adjacent. -/
theorem pend_clique {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : Fintype.card W = 7) (hE : 16 ≤ H.edgeFinset.card) (v : W)
    (hv : ∀ x y, x ≠ y → H.Adj v x → ¬ H.Adj v y) :
    ∀ a b, a ≠ v → b ≠ v → a ≠ b → H.Adj a b := by
  intro a b hav hbv hab
  by_contra hnab
  obtain ⟨e, he0, he1, he2⟩ := exists_equiv_three hn (Ne.symm hav) (Ne.symm hbv) hab
  have hs : ∀ (x : W) (k : Fin 7), e x = k → e.symm k = x := fun x k h => by rw [← h]; simp
  refine pend_fin7 (pull H e) (by rw [pull_card]; exact hE) (fun x y hxy hx hy => ?_) ?_
  · change H.Adj (e.symm 0) (e.symm x) at hx
    change H.Adj (e.symm 0) (e.symm y) at hy
    rw [hs v 0 he0] at hx hy
    exact hv _ _ (fun h => hxy (e.symm.injective h)) hx hy
  · intro h
    change H.Adj (e.symm 1) (e.symm 2) at h
    rw [hs a 1 he1, hs b 2 he2] at h
    exact hnab h

end
end K4D12
