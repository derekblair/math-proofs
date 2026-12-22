import DenseBlockPrescribed

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Traverse a block internally, reserving the one new vertex exactly
when the block is a pair. -/
theorem dense_block_piece (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z R U : Finset V)
    (ht : (∃ a, U = {a}) ∨ ∃ a b, Gᶜ.Adj a b ∧ U = {a,b})
    (hp : ∀ a b, Gᶜ.Adj a b → U = {a,b} →
      R.card+1 ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card) :
    ∃ (p : List V) (R' : Finset V),
      R ⊆ R' ∧ R'.card ≤ R.card + (if U.card = 2 then 1 else 0) ∧
      p.length = 1 + 2*(if U.card = 2 then 1 else 0) ∧
      (p ≠ [] ∧ p.IsChain G.Adj ∧ (∀ a ∈ p.head?, a ∈ U) ∧
        (∀ a ∈ p.getLast?, a ∈ U)) ∧ p.Nodup ∧
      (∀ v ∈ p, v ∈ U ∨ (v ∈ Z ∧ v ∈ R' ∧ v ∉ R)) := by
  rcases ht with ⟨a,rfl⟩ | ⟨a,b,hab,rfl⟩
  · exact ⟨[a],R,Finset.Subset.rfl,by simp,by simp,
      by simp,by simp,by simp⟩
  · let Q := Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)
    have hc := hp a b hab rfl
    change R.card+1 ≤ Q.card at hc
    have hSub : Q ⊆ (Q \ R) ∪ R := by
      intro x hx
      by_cases hr : x ∈ R
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hr⟩)
    have hh := (Finset.card_le_card hSub).trans (Finset.card_union_le (Q \ R) R)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (Q \ R).card by omega)
    obtain ⟨hzQ,hzR⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzZ,haz,hzb⟩ := Finset.mem_filter.mp hzQ
    have hab' : a ≠ b := hab.ne
    have haz' : a ≠ z := haz.ne
    have hzb' : z ≠ b := hzb.ne
    have hcard : ({a,b} : Finset V).card = 2 := by simp [hab']
    refine ⟨[a,z,b],insert z R,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      exact Finset.mem_insert_of_mem hx
    · simpa [hcard] using Finset.card_insert_le z R
    · simp [hcard]
    · simp [haz,hzb,List.isChain_cons_cons]
    · simp [hab',haz',hzb']
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨hzZ,Finset.mem_insert_self _ _,hzR⟩
      · exact Or.inl (by simp)

/-- Expand an ordered nonempty sequence of singleton and double blocks.
The reserve is respected, so the connectors are globally distinct. -/
theorem dense_block_lift_word (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (hSZ : Disjoint S Z) (k : ℕ)
    (P : Finset (Finset V)) (hSub : ∀ U ∈ P, U ⊆ S)
    (hDis : ∀ U ∈ P, ∀ T ∈ P, U ≠ T → Disjoint U T)
    (hType : ∀ U ∈ P, (∃ a, U = {a}) ∨ ∃ a b, Gᶜ.Adj a b ∧ U = {a,b})
    (hPool : ∀ U ∈ P, ∀ a b, Gᶜ.Adj a b → U = {a,b} →
       k ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card) :
    ∀ (l : List (Finset V)) (R : Finset V),
      PathDensity.InSetPath (BlockAdj G.Adj) P l →
      l.countP (fun U ↦ decide (U.card = 2)) + R.card ≤ k →
      ∃ p : List V, p.IsChain G.Adj ∧ p.Nodup ∧
        p.length = l.length + 2*(l.countP (fun U ↦ decide (U.card = 2))) ∧
        (∀ a ∈ p.head?, ∃ U ∈ l.head?, a ∈ U) ∧
        (∀ a ∈ p.getLast?, ∃ U ∈ l.getLast?, a ∈ U) ∧
        (∀ a ∈ p, (∃ U ∈ l, a ∈ U) ∨ (a ∈ Z ∧ a ∉ R)) := by
  classical
  intro l
  induction l with
  | nil =>
    intro R _ _
    exact ⟨[],by simp,by simp,by simp,by simp,by simp,by simp⟩
  | cons U t ih =>
    intro R h hb
    have hUP := h.2.2 U (by simp)
    have hcnt : (U::t).countP (fun W ↦ decide (W.card = 2)) =
        t.countP (fun W ↦ decide (W.card = 2)) + (if U.card = 2 then 1 else 0) := by
      by_cases hU : U.card = 2 <;> simp [hU,Nat.add_comm]
    rw [hcnt] at hb
    obtain ⟨q,T,hRT,hT,hLen,hq,hqN,hqMem⟩ := dense_block_piece G Z R U (hType U hUP) (by
        intro a b hab hEq
        have hc : U.card = 2 := by rw [hEq]; simp [hab.ne]
        simp only [hc,ite_true] at hb
        exact (show R.card+1 ≤ k by omega).trans (hPool U hUP a b hab hEq))
    have ht : PathDensity.InSetPath (BlockAdj G.Adj) P t :=
      ⟨(List.nodup_cons.mp h.1).2,h.2.1.tail,
        fun W hW ↦ h.2.2 W (List.mem_cons_of_mem _ hW)⟩
    obtain ⟨p,hp,hpN,hpL,hpH,hpLast,hpMem⟩ := ih T ht (by omega)
    have hqp : ∀ a ∈ q, ∀ b ∈ p, a ≠ b := by
      intro a ha b hb' he
      subst b
      rcases hqMem a ha with haU | ⟨haZ,haT,_⟩
      · rcases hpMem a hb' with ⟨W,hWt,haW⟩ | ⟨haZ,_⟩
        · have hUW : U ≠ W := fun he ↦ (List.nodup_cons.mp h.1).1 (he.symm ▸ hWt)
          exact Finset.disjoint_left.mp (hDis U hUP W (ht.2.2 W hWt) hUW) haU haW
        · exact Finset.disjoint_left.mp hSZ (hSub U hUP haU) haZ
      · rcases hpMem a hb' with ⟨W,hWt,haW⟩ | ⟨_,haT'⟩
        · exact Finset.disjoint_left.mp hSZ (hSub W (ht.2.2 W hWt) haW) haZ
        · exact haT' haT
    refine ⟨q++p,List.IsChain.append hq.2.1 hp ?_,
      List.nodup_append.mpr ⟨hqN,hpN,hqp⟩,?_,?_,?_,?_⟩
    · intro a ha b hb'
      obtain ⟨W,hWh,hbW⟩ := hpH b hb'
      have hUW : BlockAdj G.Adj U W := by
        cases t with
        | nil => simp at hWh
        | cons X v =>
          have he : X = W := by simpa using hWh
          subst W
          exact (List.isChain_cons_cons.mp h.2.1).1
      exact hUW.2 a (hq.2.2.2 a ha) b hbW
    · rw [List.length_append,hLen,hpL,List.length_cons,hcnt]
      omega
    · intro a ha
      have ha' : a ∈ q.head? := by simpa [List.head?_append,hq.1] using ha
      exact ⟨U,by simp,hq.2.2.1 a ha'⟩
    · intro a ha
      by_cases hp0 : p = []
      · have ht0 : t = [] := by
          have hz : t.length = 0 := by simp only [hp0,List.length_nil] at hpL; omega
          exact List.length_eq_zero_iff.mp hz
        subst t
        have ha' : a ∈ q.getLast? := by simpa [hp0] using ha
        exact ⟨U,by simp,hq.2.2.2 a ha'⟩
      · have ht0 : t ≠ [] := by
          intro he
          apply hp0
          apply List.length_eq_zero_iff.mp
          simpa [he] using hpL
        rw [show (U::t).getLast? = t.getLast? from List.getLast?_append_of_ne_nil [U] ht0]
        exact hpLast a (by simpa [List.getLast?_append,hp0] using ha)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases hqMem a ha with hu | ⟨hz,_,hr⟩
        · exact Or.inl ⟨U,by simp,hu⟩
        · exact Or.inr ⟨hz,hr⟩
      · rcases hpMem a ha with ⟨W,hw,ha⟩ | ⟨hz,hr⟩
        · exact Or.inl ⟨W,List.mem_cons_of_mem _ hw,ha⟩
        · exact Or.inr ⟨hz,fun hR ↦ hr (hRT hR)⟩

#print axioms dense_block_piece
#print axioms dense_block_lift_word
end StrongCliqueWeighted
