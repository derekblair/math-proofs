import SemicompletePath

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

/-- The external matching pairs seen by a given hub. Orientation does
not enter the definition. -/
noncomputable def visiblePairs (G : SimpleGraph W) (M : Finset (Sym2 W))
    (a : {e // e ∈ M}) (x : W) : Finset {e // e ∈ M} := by
  classical
  exact Finset.univ.filter (fun i ↦ i ≠ a ∧ ∃ y ∈ i.val, G.Adj x y)

theorem mem_visiblePairs (G : SimpleGraph W) (M : Finset (Sym2 W))
    (a i : {e // e ∈ M}) (x : W) :
    i ∈ visiblePairs G M a x ↔ i ≠ a ∧ ∃ y ∈ i.val, G.Adj x y := by
  classical
  simp [visiblePairs]

/-- Both ends of an anchor together see every other matched pair,
so one endpoint sees at least k pairs. -/
theorem exists_hub_of_many_strong_pairs (G H : SimpleGraph W)
    (hstrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : EdgeMatching H M)
    (k : ℕ) (hk : 1 ≤ k) (hm : 2*k ≤ M.card) :
    ∃ a : {e // e ∈ M}, ∃ x ∈ a.val, k ≤ (visiblePairs G M a x).card := by
  classical
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
  let a : {e // e ∈ M} := ⟨e,he⟩
  obtain ⟨O,_⟩ := MatchingOrientation.exists_prioritized M (fun _ ↦ True)
  let S := visiblePairs G M a (O.root a)
  let T := visiblePairs G M a (O.partner a)
  let R := (Finset.univ : Finset {e // e ∈ M}).erase a
  have hadj (i : {e // e ∈ M}) : H.Adj (O.root i) (O.partner i) := by
    have hh := hM.1 _ i.property
    rw [O.edge_eq i] at hh
    exact hh
  have hcover : R ⊆ S ∪ T := by
    intro i hi
    have hne : i ≠ a := (Finset.mem_erase.mp hi).1
    have sep {x y : W} (hx : x ∈ a.val) (hy : y ∈ i.val) :
        x ≠ y := O.disjoint_indices hM hne.symm hx hy
    rcases hstrong (hadj a) (hadj i)
      (sep (O.root_mem a) (O.root_mem i)) (sep (O.root_mem a) (O.partner_mem i))
      (sep (O.partner_mem a) (O.root_mem i)) (sep (O.partner_mem a) (O.partner_mem i))
      with hh | hh | hh | hh
    · exact Finset.mem_union_left _ ((mem_visiblePairs G M a i _).mpr
        ⟨hne,O.root i,O.root_mem i,hh⟩)
    · exact Finset.mem_union_left _ ((mem_visiblePairs G M a i _).mpr
        ⟨hne,O.partner i,O.partner_mem i,hh⟩)
    · exact Finset.mem_union_right _ ((mem_visiblePairs G M a i _).mpr
        ⟨hne,O.root i,O.root_mem i,hh⟩)
    · exact Finset.mem_union_right _ ((mem_visiblePairs G M a i _).mpr
        ⟨hne,O.partner i,O.partner_mem i,hh⟩)
  have hcard : R.card = M.card-1 := by
    dsimp [R]
    simp [Finset.card_erase_of_mem]
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le S T)
  rw [hcard] at hsum
  by_cases hS : k ≤ S.card
  · exact ⟨a,O.root a,O.root_mem a,hS⟩
  · have hT : k ≤ T.card := by omega
    exact ⟨a,O.partner a,O.partner_mem a,hT⟩

/-- Bipartite-fan portion of Cho–Choi–Kim–Park's matching cap:
when the visible pairs at each potential hub have independent first
and second sides, a strong matching of size ≥ 2k gives an actual C₂ₖ. -/
theorem cycle_from_strong_matching_of_independent_fans (G H : SimpleGraph W)
    (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : EdgeMatching H M) (k : ℕ)
    (hk : 2 ≤ k) (hm : 2*k ≤ M.card)
    (hfan : ∀ (a : {e // e ∈ M}) (x : W), x ∈ a.val →
      ∀ O : MatchingOrientation M,
      (∀ i, G.Adj x (O.partner i) → G.Adj x (O.root i)) →
      ∀ i ∈ visiblePairs G M a x, ∀ j ∈ visiblePairs G M a x, i ≠ j →
      ¬ G.Adj (O.root i) (O.root j) ∧ ¬ G.Adj (O.partner i) (O.partner j)) :
    ∃ x : W, ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 2*k := by
  classical
  obtain ⟨a,x,hxa,hcard⟩ := exists_hub_of_many_strong_pairs G H hstrong M hM k (by omega) hm
  obtain ⟨O,hO⟩ := MatchingOrientation.exists_prioritized M (G.Adj x)
  let S := visiblePairs G M a x
  let V := {i // i ∈ S}
  let u : V → W := fun i ↦ O.root i.val
  let v : V → W := fun i ↦ O.partner i.val
  have hu : Function.Injective u := by
    intro b c he
    exact Subtype.ext (O.root_injective hM he)
  have hv : Function.Injective v := by
    intro b c he
    exact Subtype.ext (O.partner_injective hM he)
  have hd : ∀ b c, u b ≠ v c := fun b c ↦ O.root_ne_any_partner hM b.val c.val
  have hn (i : V) : H.Adj (u i) (v i) := by
    have hh := hM.1 i.val.val i.val.property
    rw [O.edge_eq i.val] at hh
    exact hh
  have hc : ∀ b c : V, b ≠ c → G.Adj (v b) (u c) ∨ G.Adj (v c) (u b) := by
    intro b c hbc
    have hne : b.val ≠ c.val := fun he ↦ hbc (Subtype.ext he)
    have sep {s t : W} (hs : s ∈ b.val.val) (ht : t ∈ c.val.val) : s ≠ t :=
      O.disjoint_indices hM hne hs ht
    have hf := hfan a x hxa O hO b.val b.property c.val c.property hne
    rcases hstrong (hn b) (hn c)
      (sep (O.root_mem b.val) (O.root_mem c.val)) (sep (O.root_mem b.val) (O.partner_mem c.val))
      (sep (O.partner_mem b.val) (O.root_mem c.val)) (sep (O.partner_mem b.val) (O.partner_mem c.val))
      with hh | hh | hh | hh
    · exact (hf.1 hh).elim
    · exact Or.inr hh.symm
    · exact Or.inl hh
    · exact (hf.2 hh).elim
  have hxU : ∀ b, x ≠ u b := fun b ↦ O.disjoint_indices hM
    ((mem_visiblePairs G M a b.val x).mp b.property).1.symm hxa (O.root_mem b.val)
  have hxV : ∀ b, x ≠ v b := fun b ↦ O.disjoint_indices hM
    ((mem_visiblePairs G M a b.val x).mp b.property).1.symm hxa (O.partner_mem b.val)
  have hx : ∀ b, G.Adj x (u b) := by
    intro b
    obtain ⟨_, y, hyM, hy⟩ := (mem_visiblePairs G M a b.val x).mp b.property
    rw [O.edge_eq b.val] at hyM
    rcases Sym2.mem_iff.mp hyM with rfl | rfl
    · exact hy
    · exact hO b.val hy
  have hV : k ≤ Fintype.card V := by simpa [V,S] using hcard
  let l := (Finset.univ : Finset V).toList
  have hlen : (l.take k).length = k := by
    have hh : l.length = Fintype.card V := by simp [l]
    simp [List.length_take, Nat.min_eq_left (hh.symm ▸ hV)]
  have hlN : (l.take k).Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
  obtain ⟨p,hp,hpL⟩ := cycle_of_semicomplete_spokes G u v hu hv hd
    (fun i ↦ hHG (hn i)) hc x hxU hxV hx (l.take k) hlN (by omega)
  exact ⟨x,p,hp,hpL.trans (congrArg (2*·) hlen)⟩

#print axioms exists_hub_of_many_strong_pairs
#print axioms cycle_from_strong_matching_of_independent_fans
end StrongCliqueWeighted
