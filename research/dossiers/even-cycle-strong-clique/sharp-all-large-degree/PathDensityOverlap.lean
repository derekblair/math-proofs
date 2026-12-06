import PathDensityCore

namespace StrongCliqueWeighted.PathDensity

variable {V : Type*} [DecidableEq V]

theorem path_reverse (A : V → V → Prop) (hs : ∀ a b, A a b → A b a)
    (S : Finset V) (l : List V) (h : InSetPath A S l) :
    InSetPath A S l.reverse :=
  ⟨List.nodup_reverse.mpr h.1,
    List.isChain_reverse.mpr (h.2.1.imp hs),fun x hx ↦ h.2.2 x (by simpa using hx)⟩

theorem filter_card_le_index_of_covers {N : ℕ} (C : Finset V) (f : Fin N → V)
    (h : ∀ x ∈ C, ∃ i, f i = x) :
    C.card ≤ ((Finset.univ : Finset (Fin N)).filter (fun i ↦ f i ∈ C)).card := by
  let D := (Finset.univ : Finset (Fin N)).filter (fun i ↦ f i ∈ C)
  have hc : C ⊆ D.image f := by
    intro x hx
    obtain ⟨i,he⟩ := h x hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ hx⟩,he⟩
  exact (Finset.card_le_card hc).trans Finset.card_image_le

theorem closing_permutation_of_overlap (A : V → V → Prop)
    (hs : ∀ a b, A a b → A b a) (l : List V)
    (x y : V) (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hl : l.IsChain A) (i : ℕ) (hi : i+1 < l.length)
    (ha : A x l[i+1]) (hb : A l[i] y) :
    ∃ c, c.Perm l ∧ CloseChain A c := by
  let p := l.take (i+1)
  let q := l.drop (i+1)
  have hsplit : p++q = l := List.take_append_drop _ _
  have hf : p.head? = some x := by
    simp [p,List.head?_take,hx]
  have hpl : p.getLast? = some l[i] := by
    have hi' : i < l.length := by omega
    simp [p,List.getLast?_take,List.getElem?_eq_getElem hi']
  have hqh : q.head? = some l[i+1] := by
    simp [q,List.head?_drop,List.getElem?_eq_getElem hi]
  have hql : q.getLast? = some y := by
    have hn : q ≠ [] := fun h ↦ by simp [h] at hqh
    have hqn : q.getLast? ≠ none := fun h ↦ hn (List.getLast?_eq_none_iff.mp h)
    have hh := hy
    rw [← hsplit,List.getLast?_append] at hh
    cases he : q.getLast? with
    | none => exact (hqn he).elim
    | some z => simpa [he] using hh
  have hpc : p.IsChain A := hl.take _
  have hqc : q.reverse.IsChain A := List.isChain_reverse.mpr ((hl.drop _).imp hs)
  refine ⟨p++q.reverse,?_,?_⟩
  · rw [← hsplit]
    exact (List.reverse_perm q).append_left p
  · constructor
    · apply List.IsChain.append hpc hqc
      intro a aL b bH
      rw [hpl] at aL
      rw [List.head?_reverse,hql] at bH
      have ea : l[i] = a := by simpa using aL
      have eb : y = b := by simpa using bH
      subst a; subst b
      exact hb
    · intro a aL b bH
      rw [List.getLast?_append,List.getLast?_reverse,hqh] at aL
      rw [List.head?_append,hf] at bH
      have ea : l[i+1] = a := by simpa using aL
      have eb : x = b := by simpa using bH
      subst a; subst b
      exact hs _ _ ha

/-- The two endpoint-neighbor sets overlap in adjacent positions
when their sizes sum to more than the number of gaps. -/
theorem longest_path_closes_of_endpoint_sum (A : V → V → Prop) [DecidableRel A]
    (hs : ∀ a b, A a b → A b a) (hloop : ∀ a, ¬ A a a)
    (S : Finset V) (x : V) (t : List V)
    (hp : InSetPath A S (x::t))
    (hmax : ∀ l, InSetPath A S l → l.length ≤ (x::t).length)
    (hD : (x::t).length ≤
      (S.filter (A x)).card + (S.filter (A ((x::t).getLast (by simp)))).card) :
    ∃ c, c.Perm (x::t) ∧ CloseChain A c := by
  classical
  let l := x::t
  let y := l.getLast (by simp [l])
  have hy : l.getLast? = some y := List.getLast?_eq_some_getLast (by simp [l])
  have hrh : l.reverse.head? = some y := by rw [List.head?_reverse,hy]
  have hR : ∃ w, l.reverse = y::w := by
    cases hh : l.reverse with
    | nil => simp [hh] at hrh
    | cons z w =>
      have he : z = y := by simpa [hh] using hrh
      exact ⟨w,by simp [he]⟩
  obtain ⟨w,hw⟩ := hR
  have hRP : InSetPath A S (y::w) := hw ▸ path_reverse A hs S l hp
  have hRM : ∀ q, InSetPath A S q → q.length ≤ (y::w).length := by
    intro q hq
    rw [← hw,List.length_reverse]
    exact hmax q hq
  let first : Fin t.length → V := fun i ↦ l[i.val+1]'(by dsimp [l]; omega)
  let last : Fin t.length → V := fun i ↦ l[i.val]'(by dsimp [l]; omega)
  let L := (Finset.univ : Finset (Fin t.length)).filter (fun i ↦ first i ∈ S.filter (A x))
  let R := (Finset.univ : Finset (Fin t.length)).filter (fun i ↦ last i ∈ S.filter (A y))
  have hL : (S.filter (A x)).card ≤ L.card := by
    apply filter_card_le_index_of_covers
    intro z hz
    obtain ⟨hzS,hxz⟩ := Finset.mem_filter.mp hz
    have hzL := longest_start_contains_neighbors A S hp hmax z hzS (hs _ _ hxz)
    rcases List.mem_cons.mp hzL with he | hh
    · exact (hloop _ (he ▸ hxz)).elim
    · obtain ⟨i,hi,hz⟩ := List.getElem_of_mem hh
      refine ⟨⟨i,hi⟩,?_⟩
      change (x::t)[i+1]'(by simp;omega) = z
      rwa [List.getElem_cons_succ]
  have hR : (S.filter (A y)).card ≤ R.card := by
    apply filter_card_le_index_of_covers
    intro z hz
    obtain ⟨hzS,hyz⟩ := Finset.mem_filter.mp hz
    have hzR := longest_start_contains_neighbors A S hRP hRM z hzS (hs _ _ hyz)
    have hzL : z ∈ l := by simpa [← hw] using hzR
    have hlast : l.dropLast++[y] = l := List.dropLast_append_getLast _
    rw [← hlast] at hzL
    rcases List.mem_append.mp hzL with h | h
    · obtain ⟨i,hi,hz⟩ := List.getElem_of_mem h
      have hit : i < t.length := by
        rw [List.length_dropLast] at hi
        simpa [l] using hi
      refine ⟨⟨i,hit⟩,?_⟩
      change l[i]'(by dsimp [l];omega) = z
      simpa only [List.getElem_dropLast] using hz
    · exact (hloop _ ((List.mem_singleton.mp h) ▸ hyz)).elim
  have hov : ∃ i ∈ L, i ∈ R := by
    by_contra hn
    have hd : Disjoint L R := Finset.disjoint_left.mpr (by intro i hi hr; exact hn ⟨i,hi,hr⟩)
    have hu := Finset.card_le_card (Finset.subset_univ (L ∪ R))
    rw [Finset.card_union_of_disjoint hd] at hu
    simp only [Finset.card_univ,Fintype.card_fin] at hu
    change t.length+1 ≤ (S.filter (A x)).card+(S.filter (A y)).card at hD
    omega
  obtain ⟨i,hiL,hiR⟩ := hov
  have h1 := (Finset.mem_filter.mp ((Finset.mem_filter.mp hiL).2)).2
  have h2 := (Finset.mem_filter.mp ((Finset.mem_filter.mp hiR).2)).2
  exact closing_permutation_of_overlap A hs l x y (by simp [l]) hy hp.2.1 i.val
    (by dsimp [l];omega) h1 (hs _ _ h2)

#print axioms longest_path_closes_of_endpoint_sum
end StrongCliqueWeighted.PathDensity
