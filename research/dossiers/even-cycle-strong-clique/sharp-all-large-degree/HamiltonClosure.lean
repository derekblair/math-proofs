import HamiltonClosureStep

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V]

theorem span_path_closes_of_degree (A : V → V → Prop) [DecidableRel A]
    (hs : ∀ a b, A a b → A b a) (hloop : ∀ a, ¬A a a)
    (S : Finset V) (l : List V) (x y : V)
    (hp : InSetPath A S l) (hl : l.length = S.card)
    (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hdeg : S.card ≤ (S.filter (A x)).card+(S.filter (A y)).card) :
    ∃ c : List V, c.Perm l ∧ CloseChain A c := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    have hxa : a = x := by simpa using hx
    subst a
    have hLast : (x::t).getLast (by simp) = y := by
      have he : (x::t).getLast? = some ((x::t).getLast (by simp)) := List.getLast?_eq_some_getLast (by simp)
      exact Option.some.inj (he.symm.trans hy)
    exact longest_path_closes_of_endpoint_sum A hs hloop S x t hp
      (fun r hr ↦ by rw [hl]; exact hr.length_le) (by rw [hl,hLast]; exact hdeg)

/-- One-step degree-sum closure: a cycle spanning S after a single
edge addition can be replaced by one in the original relation. -/
theorem closechain_addlink_remove (A : V → V → Prop) [DecidableRel A]
    (hs : ∀ a b, A a b → A b a) (hloop : ∀ a, ¬A a a)
    (S : Finset V) (x y : V) (hS : 3 ≤ S.card)
    (hdeg : S.card ≤ (S.filter (A x)).card+(S.filter (A y)).card)
    (l : List V) (hn : l.Nodup) (hl : l.length = S.card) (hm : ∀ z ∈ l, z ∈ S)
    (hc : CloseChain (AddLink A x y) l) :
    ∃ c : List V, c.Perm l ∧ CloseChain A c := by
  classical
  have rebuild (t : List V) (ht : t.Perm l) (hT : t.IsChain A) (a b : V)
      (hHead : t.head? = some a) (hLast : t.getLast? = some b)
      (hEnds : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
      ∃ c : List V, c.Perm l ∧ CloseChain A c := by
    have hTL : t.length = S.card := ht.length_eq.trans hl
    have htp : InSetPath A S t :=
      ⟨ht.nodup_iff.mpr hn,hT,fun z hz ↦ hm z (ht.mem_iff.mp hz)⟩
    have hd : S.card ≤ (S.filter (A a)).card+(S.filter (A b)).card := by
      rcases hEnds with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hdeg
      · simpa only [Nat.add_comm] using hdeg
    obtain ⟨c,hcP,hcC⟩ := span_path_closes_of_degree A hs hloop S t a b htp hTL hHead hLast hd
    exact ⟨c,hcP.trans ht,hcC⟩
  by_cases hi : l.IsChain A
  · by_cases hcc : CloseChain A l
    · exact ⟨l,List.Perm.refl _,hcc⟩
    · have hnC : ¬∀ a ∈ l.getLast?, ∀ b ∈ l.head?, A a b :=
        fun he ↦ hcc ⟨hi,he⟩
      push Not at hnC
      obtain ⟨a,ha,b,hb,hab⟩ := hnC
      have hEnds : (b = x ∧ a = y) ∨ (b = y ∧ a = x) := by
        rcases hc.2 a ha b hb with hA | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact (hab hA).elim
        · exact Or.inr ⟨h2,h1⟩
        · exact Or.inl ⟨h2,h1⟩
      exact rebuild l (List.Perm.refl _) hi b a (by simpa using hb)
        (by simpa using ha) hEnds
  · obtain ⟨p,a,b,q,he,hab,hnab⟩ := split_bad_link (AddLink A x y) A l hc.1 hi
    have hEnds : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := hab.resolve_left hnab
    have hEnds' : (b = x ∧ a = y) ∨ (b = y ∧ a = x) :=
      hEnds.elim (fun h ↦ Or.inr ⟨h.2,h.1⟩) (fun h ↦ Or.inl ⟨h.2,h.1⟩)
    obtain ⟨t,ht,hT,hHead,hLast⟩ :=
      cut_added_internal_link A x y a b p q (he ▸ hn) (he ▸ (hl.symm ▸ hS))
        (he ▸ hc) hEnds
    exact rebuild t (he.symm ▸ ht) hT b a hHead hLast hEnds'

#print axioms span_path_closes_of_degree
#print axioms closechain_addlink_remove
end StrongCliqueWeighted.PathDensity
