import SingletonReservoir

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

structure EndWord (G : SimpleGraph V) (I : Finset V) where
  first : V
  last : V
  word : List V
  first_mem : first ∈ I
  last_mem : last ∈ I
  distinct : first ≠ last
  head_eq : word.head? = some first
  last_eq : word.getLast? = some last
  chain : word.IsChain G.Adj

def EndWord.tailAnchor {G : SimpleGraph V} {I : Finset V}
    (u : EndWord G I) : List (EndWord G I) → V
  | [] => u.last
  | v::t => v.tailAnchor t

/-- Join ordered disjoint nontrivial words, using one fresh singleton
for each transition and retaining all other singletons for the return. -/
theorem singleton_chain_words (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (D : ℕ)
    (hc : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D) :
    ∀ (t : List (EndWord G I)) (u : EndWord G I) (S : Finset V),
      S ⊆ I → 2*D+t.length ≤ S.card →
      ((u::t).map EndWord.word).flatten.Nodup →
      (∀ a ∈ ((u::t).map EndWord.word).flatten, a ∉ S) →
      ∃ (p : List V) (R : Finset V),
        p.IsChain G.Adj ∧ p.Nodup ∧
        p.head? = some u.first ∧ p.getLast? = some (u.tailAnchor t) ∧
        p.length = ((u::t).map EndWord.word).flatten.length+t.length ∧
        R ⊆ S ∧ R.card+t.length = S.card ∧ (∀ a ∈ p, a ∉ R) ∧
        (∀ a ∈ p, a ∈ ((u::t).map EndWord.word).flatten ∨ a ∈ S) := by
  intro t
  induction t with
  | nil =>
    intro u S _ _ hn hd
    exact ⟨u.word,S,u.chain,by simpa using hn,u.head_eq,by simpa [EndWord.tailAnchor] using u.last_eq,
      by simp,(fun _ ha ↦ ha),by simp,by simpa using hd,fun a ha ↦ Or.inl (by simpa using ha)⟩
  | cons v t ih =>
    intro u S hSI hSize hN hDis
    have hu (a : V) (ha : a ∈ u.word) : a ∉ S := by
      apply hDis
      exact List.mem_append_left _ ha
    have hv (a : V) (ha : a ∈ ((v::t).map EndWord.word).flatten) : a ∉ S := by
      apply hDis
      exact List.mem_append_right _ ha
    have huL : u.last ∈ u.word := List.mem_of_mem_getLast? (by rw [u.last_eq]; rfl)
    have hvF : v.first ∈ ((v::t).map EndWord.word).flatten :=
      List.mem_append_left _ (List.mem_of_mem_head? (by rw [v.head_eq]; rfl))
    obtain ⟨zs,_,hrel⟩ := singleton_reservoir_connectors G I S hSI D hc [(u.last,v.first)]
      (by intro p hp; simp only [List.mem_singleton] at hp; subst p
          exact ⟨u.last_mem,v.first_mem,hu _ huL,hv _ hvF⟩)
      (by simp only [List.length_cons,List.length_nil] at hSize ⊢; omega)
    cases zs with
    | nil => cases hrel
    | cons z zs =>
      cases hrel with
      | cons hz hnil =>
        cases hnil
        obtain ⟨hzS,hUz,hzV⟩ := hz
        let S' := S.erase z
        have hSub : S' ⊆ S := Finset.erase_subset _ _
        have hSC : S'.card+1 = S.card := Finset.card_erase_add_one hzS
        have hNE : u.word ≠ [] := by intro h; have h' := u.head_eq; simp [h] at h'
        have hN' : (u.word++((v::t).map EndWord.word).flatten).Nodup := hN
        obtain ⟨p,R,hPa,hPn,hPh,hPt,hPL,hRS,hRC,hPR,hPC⟩ := ih v S' (hSub.trans hSI)
          (by simp only [List.length_cons] at hSize; omega)
          (List.nodup_append.mp hN').2.1 (fun a ha har ↦ hv _ ha (hSub har))
        have hzP : z ∉ p := by
          intro hp
          rcases hPC z hp with h | h
          · exact hv z h hzS
          · exact (Finset.mem_erase.mp h).1 rfl
        have huZ : z ∉ u.word := fun h ↦ hu _ h hzS
        have hp0 : p ≠ [] := by intro h; simp [h] at hPh
        have hzChain : (z::p).IsChain G.Adj := by
          have hStart : v.first::p.tail = p := List.cons_head?_tail (by rw [hPh]; rfl)
          rw [←hStart]
          exact List.isChain_cons_cons.mpr ⟨hzV,hStart.symm ▸ hPa⟩
        refine ⟨u.word++z::p,R,?_,?_,?_,?_,?_,hRS.trans hSub,?_,?_,?_⟩
        · apply List.IsChain.append u.chain hzChain
          intro a ha b hb
          have hea : u.last = a := by simpa [u.last_eq] using ha
          have heb : z = b := by simpa using hb
          simpa [←hea,←heb] using hUz
        · refine List.nodup_append.mpr ⟨(List.nodup_append.mp hN').1,
            List.nodup_cons.mpr ⟨hzP,hPn⟩,?_⟩
          intro a ha b hb he
          subst b
          rcases List.mem_cons.mp hb with rfl | hb
          · exact huZ ha
          · rcases hPC a hb with ha' | ha'
            · exact (List.nodup_append.mp hN').2.2 a ha a ha' rfl
            · exact hu a ha (hSub ha')
        · rw [List.head?_append_of_ne_nil _ hNE,u.head_eq]
        · change (u.word++([z]++p)).getLast? = _
          rw [←List.append_assoc,List.getLast?_append_of_ne_nil _ hp0]
          exact hPt
        · change (u.word++z::p).length =
            (u.word++((v::t).map EndWord.word).flatten).length + (v::t).length
          simp only [List.length_append,List.length_cons,hPL]
          omega
        · simp only [List.length_cons]
          omega
        · intro a ha har
          rcases List.mem_append.mp ha with ha | ha
          · exact hu a ha (hSub (hRS har))
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact (Finset.mem_erase.mp (hRS har)).1 rfl
            · exact hPR a ha har
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact Or.inl (List.mem_append_left _ ha)
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inr hzS
            · rcases hPC a ha with ha | ha
              · exact Or.inl (List.mem_append_right _ ha)
              · exact Or.inr (hSub ha)

/-- The singleton-reservoir cycle enforces every oriented nontrivial
path block with a budget of 2D plus the number of those blocks. -/
theorem singleton_chain_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S : Finset V) (hSI : S ⊆ I) (D : ℕ)
    (hc : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (u : EndWord G I) (t : List (EndWord G I))
    (hSize : 2*D+t.length+1 ≤ S.card)
    (hN : ((u::t).map EndWord.word).flatten.Nodup)
    (hDis : ∀ a ∈ ((u::t).map EndWord.word).flatten, a ∉ S) :
    ∃ c : G.Walk u.first u.first, c.IsCycle ∧
      c.length = ((u::t).map EndWord.word).flatten.length+S.card := by
  obtain ⟨p,R,hP,hPN,hX,hY,hPL,hRS,hRC,hPR,_⟩ :=
    singleton_chain_words G I D hc t u S hSI (by omega) hN hDis
  have he (v : EndWord G I) (l : List (EndWord G I)) :
      v.tailAnchor l ∈ I := by
    induction l generalizing v with
    | nil => exact v.last_mem
    | cons a l ih => exact ih a
  have h₂ : 2 ≤ p.length := by
    have hx : u.first ∈ u.word := List.mem_of_mem_head? (by rw [u.head_eq]; rfl)
    have hy : u.last ∈ u.word := List.mem_of_mem_getLast? (by rw [u.last_eq]; rfl)
    let f : Finset V := {u.first,u.last}
    have hsub : f ⊆ u.word.toFinset := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp ha]
        exact List.mem_toFinset.mpr hy
    have hFew := Finset.card_le_card hsub
    have hUC : u.word.toFinset.card = u.word.length :=
      List.toFinset_card_of_nodup (List.nodup_append.mp hN).1
    have hF : f.card = 2 := by simp [f,u.distinct]
    rw [hF,hUC] at hFew
    change p.length = (u.word++(t.map EndWord.word).flatten).length+t.length at hPL
    rw [List.length_append] at hPL
    omega
  have hxy := PathDensity.ends_ne_of_nodup_length hPN h₂ hX hY
  obtain ⟨c,hC,hCL⟩ := cycle_through_singleton_reservoir G I R (hRS.trans hSI) D hc
    (by omega) u.first (u.tailAnchor t) u.first_mem (he u t) hxy p hPN hP hX hY hPR
  exact ⟨c,hC,by omega⟩

#print axioms singleton_chain_words
#print axioms singleton_chain_cycle
end StrongCliqueWeighted
