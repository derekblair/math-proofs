module

public import K4D12.Cell43
public import KGLow.Woodall_Dirac
public import KGLow.Woodall_List

/-!
  `K4D12.Ex9_27`: **Lemma 2.1** of `PROOF_K4D12.md`: every `C₈`-free graph on `≤ 9` vertices
  has `≤ 27` edges (via Dirac's 2-connected cycle theorem on 8 vertices). Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

lemma card_subtype_ne' {W : Type*} [Fintype W] [DecidableEq W] (w : W) :
    Fintype.card {x : W | x ≠ w} = Fintype.card W - 1 := by
  rw [Fintype.card_subtype]
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun x => x = w)
  have h1 : (Finset.univ.filter fun x => x = w) = {w} := by ext x; simp
  have h2 : (Finset.univ.filter fun x : W => x ∈ {y | y ≠ w}) =
      (Finset.univ.filter fun x => ¬ x = w) := by
    ext x; simp [ne_eq]
  simp only [h1, Finset.card_singleton, Finset.card_univ] at hp
  rw [h2]; omega

lemma preconn_of_common {X : Type*} (F : SimpleGraph X)
    (h : ∀ a b, a ≠ b → ¬ F.Adj a b → ∃ c, F.Adj a c ∧ F.Adj c b) : F.Preconnected := by
  intro a b
  by_cases hab : a = b
  · subst hab; exact Reachable.refl a
  by_cases hadj : F.Adj a b
  · exact hadj.reachable
  obtain ⟨c, h1, h2⟩ := h a b hab hadj
  exact h1.reachable.trans h2.reachable

lemma common_nbr {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (hn : Fintype.card X = 8) (hd : ∀ v, 4 ≤ F.degree v) (E : Finset X) (hE : E.card ≤ 1)
    {a b : X} (ha : a ∉ E) (hb : b ∉ E) (hab : a ≠ b) (hadj : ¬ F.Adj a b) :
    ∃ c, c ∉ E ∧ F.Adj a c ∧ F.Adj c b := by
  by_contra hno
  push Not at hno
  let Na := F.neighborFinset a \ E
  let Nb := F.neighborFinset b \ E
  let R := (Eᶜ.erase a).erase b
  have hdisj : Disjoint Na Nb := Finset.disjoint_left.mpr fun c hca hcb => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hca
    obtain ⟨h3, _⟩ := Finset.mem_sdiff.mp hcb
    exact hno c h2 ((F.mem_neighborFinset a c).mp h1) ((F.mem_neighborFinset b c).mp h3).symm
  have hsub : Na ∪ Nb ⊆ R := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
      have hac := (F.mem_neighborFinset a c).mp h1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_compl.mpr h2⟩⟩
      · rintro rfl; exact hadj hac
      · rintro rfl; exact F.irrefl hac
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
      have hbc := (F.mem_neighborFinset b c).mp h1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_compl.mpr h2⟩⟩
      · rintro rfl; exact F.irrefl hbc
      · rintro rfl; exact hadj hbc.symm
  have hR : R.card = 8 - E.card - 2 := by
    have hbE : b ∈ Eᶜ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_compl.mpr hb⟩
    rw [Finset.card_erase_of_mem hbE, Finset.card_erase_of_mem (Finset.mem_compl.mpr ha),
      Finset.card_compl, hn]
    omega
  have hNa := Finset.card_le_card_sdiff_add_card (s := F.neighborFinset a) (t := E)
  have hNb := Finset.card_le_card_sdiff_add_card (s := F.neighborFinset b) (t := E)
  rw [F.card_neighborFinset_eq_degree] at hNa hNb
  have hU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hU
  have := hd a; have := hd b
  change (F.neighborFinset a \ E).card + (F.neighborFinset b \ E).card ≤ R.card at hU
  omega

/-- **(D8)** An 8-vertex graph with minimum degree `≥ 4` contains a `C₈`. -/
theorem d8 {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (hn : Fintype.card X = 8) (hd : ∀ v, 4 ≤ F.degree v) :
    ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8 := by
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hpre : F.Preconnected := preconn_of_common F fun a b hab hadj => by
    obtain ⟨c, -, h1, h2⟩ := common_nbr F hn hd ∅ (by simp) (Finset.notMem_empty a)
      (Finset.notMem_empty b) hab hadj
    exact ⟨c, h1, h2⟩
  have h2 : IsTwoConnected F := by
    refine ⟨by omega, ⟨hpre⟩, fun v => ?_⟩
    refine preconn_of_common _ fun a b hab hadj => ?_
    have hav : a.1 ∉ ({v} : Finset X) := Finset.notMem_singleton.mpr a.2
    have hbv : b.1 ∉ ({v} : Finset X) := Finset.notMem_singleton.mpr b.2
    obtain ⟨c, hc, h1, h2⟩ := common_nbr F hn hd {v} (by simp) hav hbv
      (fun h => hab (Subtype.ext h)) (fun h => hadj h)
    exact ⟨⟨c, by simpa using hc⟩, h1, h2⟩
  obtain ⟨u, p, hp, hlen⟩ := dirac_two_connected_cycle F h2 (s := 4) (by omega) hd
  refine ⟨u, p, hp, le_antisymm ?_ (by rw [hn] at hlen; simpa using hlen)⟩
  have h1 := hp.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support, hn] at h1
  omega

/-- A Hamilton path inside a clique between any two distinct vertices. -/
lemma path_in_clique {X : Type*} [DecidableEq X] {F : SimpleGraph X} {S : Finset X}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F.Adj a b) {x x' : X} (hx : x ∈ S) (hx' : x' ∈ S)
    (hxx : x ≠ x') :
    ∃ P : List X, P.length = S.card ∧ P.Nodup ∧ P.IsChain F.Adj ∧ P.head? = some x ∧
      P.getLast? = some x' ∧ ∀ v ∈ P, v ∈ S := by
  let R := (S.erase x).erase x'
  have hx'R : x' ∉ R := Finset.notMem_erase x' _
  have hxR : x ∉ R := fun h => Finset.notMem_erase x _ (Finset.mem_of_mem_erase h)
  have hR : R.card + 2 = S.card := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxx, hx'⟩)
    have h2 := Finset.card_erase_of_mem hx
    have h3 : 2 ≤ S.card := by
      have : ({x, x'} : Finset X) ⊆ S := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have h := Finset.card_le_card this
      rwa [Finset.card_pair hxx] at h
    change R.card = _ at h1
    omega
  have hRK : ∀ v ∈ R, v ∈ S := fun v hv => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
  let P := x :: (R.toList ++ [x'])
  have hmem : ∀ v ∈ P, v ∈ S := by
    intro v hv
    simp only [P, List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact hx
    · exact hRK v hv
    · exact hx'
  have hnd : P.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, Finset.mem_toList, List.mem_singleton, not_or]
      exact ⟨hxR, hxx⟩
    · refine List.nodup_append.mpr ⟨R.nodup_toList, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hx'R (Finset.mem_toList.mp ha)
  have hch : P.IsChain F.Adj := by
    have : ∀ (L : List X), (∀ v ∈ L, v ∈ S) → L.Nodup → L.IsChain F.Adj := by
      intro L
      induction L with
      | nil => intro _ _; exact List.IsChain.nil
      | cons a L ih =>
        intro hL hnd
        cases L with
        | nil => exact List.isChain_singleton _
        | cons b L =>
          rw [List.isChain_cons_cons]
          refine ⟨hcl a (hL a (by simp)) b (hL b (by simp)) ?_,
            ih (fun v hv => hL v (List.mem_cons_of_mem _ hv)) hnd.of_cons⟩
          intro h; subst h; exact (List.nodup_cons.mp hnd).1 (by simp)
    exact this P hmem hnd
  refine ⟨P, ?_, hnd, hch, rfl, ?_, hmem⟩
  · simp only [P, List.length_cons, List.length_append, Finset.length_toList]
    omega
  · show (x :: (R.toList ++ [x'])).getLast? = some x'
    rw [← List.cons_append]; exact List.getLast?_concat

/-- A graph on `m` vertices with `≥ C(m,2)` edges is complete. -/
lemma adj_of_full {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (hE : (Fintype.card X).choose 2 ≤ F.edgeFinset.card) {a b : X} (hab : a ≠ b) : F.Adj a b := by
  by_contra h
  have hsub : F.edgeFinset ⊆ (⊤ : SimpleGraph X).edgeFinset.erase s(a, b) := by
    intro e he
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; exact h ((F.mem_edgeFinset).mp he)
    · rw [SimpleGraph.mem_edgeFinset]
      have := (F.mem_edgeFinset).mp he
      induction e using Sym2.ind with
      | _ x y => exact (F.ne_of_adj this)
  have h1 := Finset.card_le_card hsub
  have hmem : s(a, b) ∈ (⊤ : SimpleGraph X).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hab
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h1
  have hpos : 0 < (Fintype.card X).choose 2 := by
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
  omega

/-- Every `C₈`-free 8-vertex graph has `≤ 23` edges. -/
theorem l8 {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X) [DecidableRel F.Adj]
    (hn : Fintype.card X = 8) (hE : 24 ≤ F.edgeFinset.card) :
    ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8 := by
  by_cases hd : ∀ v, 4 ≤ F.degree v
  · exact d8 F hn hd
  push Not at hd
  obtain ⟨y, hy⟩ := hd
  by_contra hC8
  let F2 := F.induce {x : X | x ≠ y}
  have hsplit := card_edgeFinset_induce_ne F y
  have hc2 : Fintype.card {x : X | x ≠ y} = 7 := by rw [card_subtype_ne', hn]
  have hF2 := F2.card_edgeFinset_le_card_choose_two
  rw [hc2] at hF2
  have hF2' : (Fintype.card {x : X | x ≠ y}).choose 2 ≤ F2.edgeFinset.card := by
    rw [hc2]; change 21 ≤ _
    change F2.edgeFinset.card + F.degree y = _ at hsplit
    have : (7 : ℕ).choose 2 = 21 := by decide
    omega
  let S : Finset X := Finset.univ.erase y
  have hScard : S.card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hn]
  have hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F.Adj a b := fun a ha b hb hab =>
    adj_of_full F2 hF2' (a := ⟨a, (Finset.mem_erase.mp ha).1⟩) (b := ⟨b, (Finset.mem_erase.mp hb).1⟩)
      (fun h => hab (congrArg Subtype.val h))
  have hdeg2 : 2 ≤ F.degree y := by
    change F2.edgeFinset.card + F.degree y = _ at hsplit
    have : (7 : ℕ).choose 2 = 21 := by decide
    omega
  rw [← F.card_neighborFinset_eq_degree] at hdeg2
  obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp hdeg2
  have hbS : b ∈ S := Finset.mem_erase.mpr ⟨fun h => F.irrefl (h ▸ (F.mem_neighborFinset y b).mp hb), Finset.mem_univ _⟩
  have hb'S : b' ∈ S := Finset.mem_erase.mpr ⟨fun h => F.irrefl (h ▸ (F.mem_neighborFinset y b').mp hb'), Finset.mem_univ _⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := path_in_clique hcl hbS hb'S hbb
  exact c8_of_path7 (G := F) (K := S) hC8 (by rw [h1, hScard]) h2 h3 h4 h5 h6
    (Finset.notMem_erase y _) ((F.mem_neighborFinset y b).mp hb) ((F.mem_neighborFinset y b').mp hb')

lemma degree_induce_ne_ge {X : Type*} [Fintype X] [DecidableEq X] (F : SimpleGraph X)
    [DecidableRel F.Adj] (x : X) (y : {z : X | z ≠ x}) :
    F.degree y.1 ≤ (F.induce {z : X | z ≠ x}).degree y + 1 := by
  have hsub : F.neighborFinset y.1 ⊆
      insert x (((F.induce {z : X | z ≠ x}).neighborFinset y).map (Function.Embedding.subtype _)) := by
    intro w hw
    by_cases hwx : w = x
    · exact Finset.mem_insert.mpr (Or.inl hwx)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨w, hwx⟩, ?_, rfl⟩))
      rw [SimpleGraph.mem_neighborFinset]
      exact (F.mem_neighborFinset _ _).mp hw
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rwa [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree] at h

/-- **Lemma 2.1 (`h(4) ≤ 27`).** Every `C₈`-free graph on `≤ 9` vertices has `≤ 27` edges. -/
theorem c8free_n_le_9_edges_le_27 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (hn : Fintype.card W ≤ 9)
    (hC8 : ¬ ∃ (u : W) (p : K.Walk u u), p.IsCycle ∧ p.length = 8) :
    K.edgeFinset.card ≤ 27 := by
  by_contra hgt
  push Not at hgt
  have hch := K.card_edgeFinset_le_card_choose_two
  have hn8 : 8 ≤ Fintype.card W := by
    by_contra h
    have := Nat.choose_le_choose 2 (show Fintype.card W ≤ 7 by omega)
    have : (7 : ℕ).choose 2 = 21 := by decide
    omega
  rcases (by omega : Fintype.card W = 8 ∨ Fintype.card W = 9) with h8 | h9
  · exact hC8 (l8 K h8 (by omega))
  · let lift : ∀ x : W, (∃ (u : {z : W | z ≠ x}) (p : (K.induce {z : W | z ≠ x}).Walk u u),
        p.IsCycle ∧ p.length = 8) → False := fun x ⟨u, p, hp, hl⟩ => by
      obtain ⟨u', q, hq, hql⟩ := isCycle_induce_of_subset hp
      exact hC8 ⟨u', q, hq, hql.trans hl⟩
    have hc8 : ∀ x : W, Fintype.card {z : W | z ≠ x} = 8 := fun x => by rw [card_subtype_ne', h9]
    by_cases hd : ∃ x, K.degree x ≤ 4
    · obtain ⟨x, hx⟩ := hd
      have hs := card_edgeFinset_induce_ne K x
      exact lift x (l8 _ (hc8 x) (by omega))
    · push Not at hd
      have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x⟩ := hne
      refine lift x (d8 _ (hc8 x) fun y => ?_)
      have := degree_induce_ne_ge K x y
      have := hd y.1
      omega

end
end K4D12
