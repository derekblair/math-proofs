import PathDensityOverlap

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V]

/-- The relation given by adjoining one undirected edge. -/
def AddLink (A : V → V → Prop) (x y : V) (a b : V) : Prop :=
  A a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem chain_imp_mem (A B : V → V → Prop) (l : List V) (h : l.IsChain A)
    (hm : ∀ a ∈ l, ∀ b ∈ l, A a b → B a b) : l.IsChain B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      obtain ⟨hab,hbt⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hm a (by simp) b (by simp) hab,
        ih hbt (fun a ha b hb hab ↦ hm a (List.mem_cons_of_mem _ ha) b
          (List.mem_cons_of_mem _ hb) hab)⟩

/-- Locate a consecutive pair on which an implication to a smaller
adjacency relation fails. -/
theorem split_bad_link (A B : V → V → Prop) (l : List V)
    (h : l.IsChain A) (hn : ¬l.IsChain B) :
    ∃ p a b q, l = p ++ a::b::q ∧ A a b ∧ ¬B a b := by
  induction l with
  | nil => exact (hn (by simp)).elim
  | cons a t ih =>
    cases t with
    | nil => exact (hn (by simp)).elim
    | cons b q =>
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp h
      by_cases hb : B a b
      · obtain ⟨p,u,v,w,he,ha,hb'⟩ := ih ht
          (fun h' ↦ hn (List.isChain_cons_cons.mpr ⟨hb,h'⟩))
        exact ⟨a::p,u,v,w,by simpa only [List.cons_append] using congrArg (a::·) he,ha,hb'⟩
      · exact ⟨[],a,b,q,rfl,hab,hb⟩

theorem chain_add_link_of_missing_end (A : V → V → Prop) (x y : V) (l : List V)
    (h : l.IsChain (AddLink A x y)) (hm : x ∉ l ∨ y ∉ l) : l.IsChain A := by
  apply chain_imp_mem _ _ _ h
  intro a ha b hb hh
  rcases hh with hh | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hh
  · exact (hm.elim (fun h' ↦ h' ha) (fun h' ↦ h' hb)).elim
  · exact (hm.elim (fun h' ↦ h' hb) (fun h' ↦ h' ha)).elim

/-- If a cyclic order uses the added edge internally, cut at that edge.
Nodup forbids another occurrence of it. -/
theorem cut_added_internal_link (A : V → V → Prop) (x y a b : V) (p q : List V)
    (hn : (p++a::b::q).Nodup) (hlen : 3 ≤ (p++a::b::q).length)
    (hc : CloseChain (AddLink A x y) (p++a::b::q))
    (hab : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    ∃ t : List V, t.Perm (p++a::b::q) ∧ t.IsChain A ∧
      t.head? = some b ∧ t.getLast? = some a := by
  have hn' : (p++[a]++(b::q)).Nodup := by simpa [List.append_assoc] using hn
  have hnP := (List.nodup_append.mp hn').1
  have hnQ := (List.nodup_append.mp hn').2.1
  have hD := (List.nodup_append.mp hn').2.2
  have haP : a ∈ p++[a] := by simp
  have hbQ : b ∈ b::q := by simp
  have haNot : a ∉ b::q := fun h ↦ hD a haP a h rfl
  have hbNot : b ∉ p++[a] := fun h ↦ hD b h b hbQ rfl
  have hC' : CloseChain (AddLink A x y) (p++[a]++(b::q)) := by
    simpa [List.append_assoc] using hc
  have hPC0 := hC'.1.prefix (List.prefix_append (p++[a]) (b::q))
  have hQC0 := hC'.1.suffix (List.suffix_append (p++[a]) (b::q))
  have hPC := chain_add_link_of_missing_end A x y _ hPC0 (by
    rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact Or.inr hbNot
    · exact Or.inl hbNot)
  have hQC := chain_add_link_of_missing_end A x y _ hQC0 (by
    rcases hab with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact Or.inl haNot
    · exact Or.inr haNot)
  refine ⟨(b::q)++(p++[a]),?_,?_,by simp,by rw [List.getLast?_append,List.getLast?_append]; simp⟩
  · simpa [List.append_assoc] using (List.perm_append_comm (l₁ := b::q) (l₂ := p++[a]))
  · apply List.IsChain.append hQC hPC
    intro u hu v hv
    have huM : u ∈ b::q := List.mem_of_mem_getLast? hu
    have hvM : v ∈ p++[a] := List.mem_of_mem_head? hv
    have hAdd := hC'.2 u (by simpa [List.getLast?_append] using hu)
      v (by simpa [List.head?_append] using hv)
    rcases hAdd with hA | hxy | hyx
    · exact hA
    all_goals
      have hEnds : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact Or.inl ‹_› | exact Or.inr ‹_›
      rcases hEnds with ⟨hua,hvb⟩ | ⟨hub,hva⟩
      · subst u; subst v
        exact (haNot huM).elim
      · subst u; subst v
        have hp : p = [] := by
          cases p with
          | nil => rfl
          | cons z t =>
            have he : z = a := by simpa using hv
            subst z
            exact (List.nodup_cons.mp hnP).1 (by simp) |>.elim
        have hq : q = [] := by
          cases q with
          | nil => rfl
          | cons z t =>
            have hm : b ∈ (z::t) := List.mem_of_mem_getLast? (by simpa using hu)
            exact (List.nodup_cons.mp hnQ).1 hm |>.elim
        simp [hp,hq] at hlen

#print axioms cut_added_internal_link
end StrongCliqueWeighted.PathDensity
