import PathDegeneracy

namespace StrongCliqueWeighted.PathDensity

variable {V : Type*} [DecidableEq V]

def InSetPath (A : V → V → Prop) (S : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain A ∧ ∀ x ∈ l, x ∈ S

theorem InSetPath.length_le {A : V → V → Prop} {S : Finset V} {l : List V}
    (h : InSetPath A S l) : l.length ≤ S.card := by
  have hs : l.toFinset ⊆ S := fun a ha ↦ h.2.2 a (List.mem_toFinset.mp ha)
  have hC := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup h.1] using hC

theorem exists_longest_path_in (A : V → V → Prop) (S : Finset V) :
    ∃ l, InSetPath A S l ∧ ∀ t, InSetPath A S t → t.length ≤ l.length := by
  classical
  let L := (Finset.range (S.card+1)).filter (fun k ↦ ∃ l : List V, InSetPath A S l ∧ l.length = k)
  have hn : L.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    exact ⟨[],by simp [InSetPath],rfl⟩
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image L id hn
  obtain ⟨l,hl,hln⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨l,hl,?_⟩
  intro t ht
  rw [hln]
  exact hm t.length (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have H := ht.length_le; omega),t,ht,rfl⟩)

theorem longest_start_contains_neighbors (A : V → V → Prop) (S : Finset V)
    {x : V} {l : List V} (hp : InSetPath A S (x::l))
    (hmax : ∀ t, InSetPath A S t → t.length ≤ (x::l).length)
    (y : V) (hy : y ∈ S) (hA : A y x) :
    y ∈ x::l := by
  by_contra h
  have hp' : InSetPath A S (y::x::l) := by
    refine ⟨List.nodup_cons.mpr ⟨h,hp.1⟩,List.isChain_cons_cons.mpr ⟨hA,hp.2.1⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hy
    · exact hp.2.2 a ha
  have hn := hmax _ hp'
  simp at hn

/-- Cyclic order; the closing adjacency may reuse the sole edge when
the word has two vertices. No cycle axiom is needed for rotation. -/
def CloseChain (A : V → V → Prop) (l : List V) : Prop :=
  l.IsChain A ∧ ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, A a b

theorem chain_of_rotate_split (A : V → V → Prop) (s t : List V)
    (h : CloseChain A (s++t)) : (t++s).IsChain A := by
  have hs : s.IsChain A := h.1.prefix (List.prefix_append s t)
  have ht : t.IsChain A := h.1.suffix (List.suffix_append s t)
  apply List.IsChain.append ht hs
  intro a ha b hb
  have hnS : s ≠ [] := by intro e; simp [e] at hb
  have hnT : t ≠ [] := by intro e; simp [e] at ha
  apply h.2 a _ b _
  · simpa [List.getLast?_append,hnT] using ha
  · simpa [List.head?_append,hnS] using hb

theorem exists_reordered_start_of_close_chain (A : V → V → Prop) (l : List V)
    (h : CloseChain A l) (x : V) (hx : x ∈ l) :
    ∃ t, (x::t).Perm l ∧ (x::t).IsChain A := by
  obtain ⟨p,q,hL⟩ := List.append_of_mem hx
  subst l
  have hh := chain_of_rotate_split A p (x::q) h
  refine ⟨q++p,?_,?_⟩
  · simpa using (List.perm_append_comm (l₁ := x::q) (l₂ := p))
  · exact hh

/-- If a longest path can be closed into a cyclic order on the same
vertices, then its vertex set is isolated in the induced graph. -/
theorem closed_longest_path_no_exit (A : V → V → Prop)
    (S : Finset V) (l : List V) (hc : CloseChain A l)
    (hl : InSetPath A S l)
    (hmax : ∀ t, InSetPath A S t → t.length ≤ l.length) :
    ∀ x ∈ l, ∀ y ∈ S, A y x → y ∈ l := by
  intro x hx y hy hA
  obtain ⟨t,hp,ht⟩ := exists_reordered_start_of_close_chain A l hc x hx
  have hs : InSetPath A S (x::t) :=
    ⟨hp.nodup_iff.mpr hl.1,ht,fun a ha ↦ hl.2.2 a (hp.mem_iff.mp ha)⟩
  have hmax' : ∀ u, InSetPath A S u → u.length ≤ (x::t).length := by
    intro u hu
    rw [hp.length_eq]
    exact hmax u hu
  exact hp.mem_iff.mp (longest_start_contains_neighbors A S hs hmax' y hy hA)

#print axioms closed_longest_path_no_exit
end StrongCliqueWeighted.PathDensity
