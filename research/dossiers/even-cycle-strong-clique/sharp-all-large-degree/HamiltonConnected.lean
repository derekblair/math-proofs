import HamiltonDummy

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V]

theorem close_chain_swap (A : V → V → Prop) (p q : List V)
    (h : CloseChain A (p++q)) : CloseChain A (q++p) := by
  by_cases hp : p = []
  · simpa [hp] using h
  by_cases hq : q = []
  · simpa [hq] using h
  refine ⟨chain_of_rotate_split A p q h,?_⟩
  intro a ha b hb
  have ha' : a ∈ p.getLast? := by simpa [List.getLast?_append,hp] using ha
  have hb' : b ∈ q.head? := by simpa [List.head?_append,hq] using hb
  exact (List.isChain_append.mp h.1).2.2 a ha' b hb'

theorem list_map_some_of_no_none (t : List (Option V)) (h : none ∉ t) :
    ∃ l : List V, l.map some = t := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    cases a with
    | none => exact (h (by simp)).elim
    | some a =>
      obtain ⟨l,he⟩ := ih (fun hn ↦ h (List.mem_cons_of_mem _ hn))
      exact ⟨a::l,by simp only [List.map_cons,he]⟩

theorem ends_ne_of_nodup_length {l : List V} {a b : V}
    (hn : l.Nodup) (h₂ : 2 ≤ l.length)
    (ha : l.head? = some a) (hb : l.getLast? = some b) : a ≠ b := by
  cases l with
  | nil => simp at h₂
  | cons z r =>
    have he : z = a := by simpa using ha
    subst z
    have hr : r ≠ [] := by intro h; simp [h] at h₂
    have hb' : r.getLast? = some b := by
      have h0 := hb
      rw [show a::r = [a]++r by rfl,List.getLast?_append] at h0
      cases hh : r.getLast? with
      | none => exact (hr (List.getLast?_eq_none_iff.mp hh)).elim
      | some u => simpa [hh] using h0
    have hbm : b ∈ r := List.mem_of_mem_getLast? (by simp [hb'])
    exact fun h ↦ (List.nodup_cons.mp hn).1 (h.symm ▸ hbm)

/-- Finite Hamilton-connectedness by degree sums, with prescribed
endpoints and no adjacency hypothesis on those two endpoints. -/
theorem spanning_path_prescribed_of_degree (A : V → V → Prop) [DecidableRel A]
    (hs : ∀ a b, A a b → A b a) (hl : ∀ a, ¬A a a)
    (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hDeg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬A a b →
      S.card+1 ≤ (S.filter (A a)).card+(S.filter (A b)).card) :
    ∃ l : List V, InSetPath A S l ∧ l.length = S.card ∧
      l.head? = some x ∧ l.getLast? = some y := by
  obtain ⟨c,hcN,hcL,hcM,hc⟩ := dummy_cycle_from_real_degree A hs hl S x y hx hy hxy hDeg
  have hn : (none : Option V) ∈ c := (hcM _).mpr (Or.inl rfl)
  obtain ⟨p,q,he⟩ := List.append_of_mem hn
  let t := q++p
  have hP : (none::t).Perm c := by
    rw [he]
    exact List.perm_append_comm (l₁ := none::q) (l₂ := p)
  have hC : CloseChain (DummyLink A x y) (none::t) := by
    exact close_chain_swap _ p (none::q) (he ▸ hc)
  have hN : (none::t).Nodup := hP.nodup_iff.mpr hcN
  obtain ⟨l,heL⟩ := list_map_some_of_no_none t (List.nodup_cons.mp hN).1
  have hLen : l.length = S.card := by
    have hr := hP.length_eq.trans hcL
    change t.length+1 = S.card+1 at hr
    rw [← heL,List.length_map] at hr
    omega
  have hSX : 2 ≤ S.card := by
    classical
    have hSub : ({x,y} : Finset V) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hx
      · rwa [Finset.mem_singleton.mp h]
    simpa [hxy] using Finset.card_le_card hSub
  have hlN : l.Nodup := by
    have hh := (List.nodup_cons.mp hN).2
    rw [← heL] at hh
    exact List.Nodup.of_map some hh
  have hlA : l.IsChain A := by
    have hh := hC.1.suffix (List.suffix_append [none] t)
    rw [← heL,List.isChain_map] at hh
    exact hh
  have hlS (a : V) (ha : a ∈ l) : a ∈ S := by
    have htM : some a ∈ none::t :=
      List.mem_cons_of_mem _ (heL ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)
    rcases (hcM _).mp (hP.mem_iff.mp htM) with h | ⟨u,hu,h⟩
    · cases h
    · exact (Option.some.inj h).symm ▸ hu
  have hlNon : l ≠ [] := by intro h; simp [h] at hLen; omega
  let a := l.head hlNon
  let b := l.getLast hlNon
  have ha : l.head? = some a := List.head?_eq_some_head hlNon
  have hb : l.getLast? = some b := List.getLast?_eq_some_getLast hlNon
  have haT : t.head? = some (some a) := by
    rw [← heL,List.head?_map,ha]
    rfl
  have hbT : t.getLast? = some (some b) := by
    rw [← heL,List.getLast?_map,hb]
    rfl
  have haD : a = x ∨ a = y := by
    cases hh : t with
    | nil => simp [hh] at haT
    | cons u v =>
      have hu : u = some a := by simpa [hh] using haT
      rw [hh,hu] at hC
      exact (List.isChain_cons_cons.mp hC.1).1
  have hbD : b = x ∨ b = y := by
    apply hC.2 (some b) _ none (by simp)
    change some b ∈ ([none]++t).getLast?
    rw [List.getLast?_append,hbT]
    simp
  have hne : a ≠ b := ends_ne_of_nodup_length hlN (hLen ▸ hSX) ha hb
  have hp : InSetPath A S l := ⟨hlN,hlA,hlS⟩
  rcases haD with hax | hay <;> rcases hbD with hbx | hby
  · exact (hne (hax.trans hbx.symm)).elim
  · exact ⟨l,hp,hLen,ha.trans (congrArg some hax),hb.trans (congrArg some hby)⟩
  · exact ⟨l.reverse,path_reverse A hs S l hp,by simpa using hLen,
      by rw [List.head?_reverse,hb,hbx],by rw [List.getLast?_reverse,ha,hay]⟩
  · exact (hne (hay.trans hby.symm)).elim

#print axioms spanning_path_prescribed_of_degree
end StrongCliqueWeighted.PathDensity
