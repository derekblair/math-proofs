import DenseBlockPath
import CliqueBlockCycle

namespace StrongCliqueWeighted
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Glue disjoint paths in an ordered anchor graph. The paths may have
any length; only their endpoints must lie in the corresponding block. -/
theorem ordered_anchor_expansion (G : SimpleGraph V) (P : Finset (Finset V))
    (word : Finset V → List V)
    (hw : ∀ U ∈ P, AnchoredBlock G.Adj U (word U))
    (hn : ∀ U ∈ P, (word U).Nodup)
    (hd : ∀ U ∈ P, ∀ T ∈ P, U ≠ T → ∀ a ∈ word U, a ∉ word T) :
    ∀ l : List (Finset V), PathDensity.InSetPath (BlockAdj G.Adj) P l →
    let p := l.flatMap word
    p.IsChain G.Adj ∧ p.Nodup ∧
      (l ≠ [] → p ≠ []) ∧
      (∀ a ∈ p.head?, ∃ U ∈ l.head?, a ∈ U) ∧
      (∀ a ∈ p.getLast?, ∃ U ∈ l.getLast?, a ∈ U) ∧
      p.length = ∑ U ∈ l.toFinset, (word U).length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons U t ih =>
    intro h
    have hUP := h.2.2 U (by simp)
    have hU := hw U hUP
    have ht : PathDensity.InSetPath (BlockAdj G.Adj) P t :=
      ⟨(List.nodup_cons.mp h.1).2,h.2.1.tail,fun W hW ↦ h.2.2 W (List.mem_cons_of_mem _ hW)⟩
    obtain ⟨hp,hpn,hp0,hph,hpl,hplen⟩ := ih ht
    change (word U++t.flatMap word).IsChain G.Adj ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨List.IsChain.append hU.2.1 hp ?_,List.nodup_append.mpr
      ⟨hn U hUP,hpn,?_⟩,?_,?_,?_,?_⟩
    · intro a ha b hb
      obtain ⟨W,hWh,hbW⟩ := hph b hb
      have hUW : BlockAdj G.Adj U W := by
        cases t with
        | nil => simp at hWh
        | cons X u =>
          have he : X = W := by simpa using hWh
          subst W
          exact (List.isChain_cons_cons.mp h.2.1).1
      exact hUW.2 a (hU.2.2.2 a ha) b hbW
    · intro a ha b hb he
      subst b
      obtain ⟨W,hWt,haW⟩ := List.mem_flatMap.mp hb
      have hUW : U ≠ W := fun he ↦ (List.nodup_cons.mp h.1).1 (he.symm ▸ hWt)
      exact hd U hUP W (ht.2.2 W hWt) hUW a ha haW
    · intro _
      change word U++t.flatMap word ≠ []
      simp [hU.1]
    · intro a ha
      change a ∈ (word U++t.flatMap word).head? at ha
      rw [List.head?_append_of_ne_nil (word U) hU.1] at ha
      exact ⟨U,by simp,hU.2.2.1 a ha⟩
    · intro a ha
      change a ∈ (word U++t.flatMap word).getLast? at ha
      by_cases ht0 : t = []
      · subst t
        exact ⟨U,by simp,hU.2.2.2 a (by simpa using ha)⟩
      · rw [List.getLast?_append_of_ne_nil (word U) (hp0 ht0)] at ha
        rw [show (U::t).getLast? = t.getLast? from List.getLast?_append_of_ne_nil [U] ht0]
        exact hpl a ha
    · change (word U++t.flatMap word).length = _
      rw [List.length_append,hplen,List.toFinset_cons,Finset.sum_insert]
      exact fun hU' ↦ (List.nodup_cons.mp h.1).1 (List.mem_toFinset.mp hU')

/-- Turn all the supplied disjoint path blocks into one simple ambient
cycle. Only their one- or two-vertex anchor sets enter the degree cap. -/
theorem dense_anchor_cycle (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset (Finset V))
    (hS : ∀ U ∈ P, U ⊆ S)
    (hD : ∀ U ∈ P, ∀ W ∈ P, U ≠ W → Disjoint U W)
    (D : ℕ) (hcap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hsize : ∀ U ∈ P, U.card ≤ 2) (hC : 4*D+3 ≤ P.card)
    (word : Finset V → List V)
    (hw : ∀ U ∈ P, AnchoredBlock G.Adj U (word U))
    (hn : ∀ U ∈ P, (word U).Nodup)
    (hd : ∀ U ∈ P, ∀ W ∈ P, U ≠ W → ∀ a ∈ word U, a ∉ word W) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length = ∑ U ∈ P, (word U).length := by
  classical
  obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  letI : DecidableRel (BlockAdj G.Adj) := Classical.decRel _
  have hLower := block_neighbor_lower G.Adj S P U hU hS hD D hcap (hsize U hU)
  obtain ⟨W,hW⟩ := Finset.card_pos.mp
    (show 0 < (P.filter (BlockAdj G.Adj U)).card by omega)
  obtain ⟨hWP,hUW⟩ := Finset.mem_filter.mp hW
  obtain ⟨l,hl,hll,hlh,hlt⟩ := dense_block_spanning_order G.Adj
    (fun _ _ h ↦ h.symm) S P hS hD D hcap hsize hC U W hU hWP hUW.1
  obtain ⟨hp,hpn,hp0,hph,hpt,hplen⟩ := ordered_anchor_expansion G P word hw hn hd l hl
  have hl0 : l ≠ [] := by intro he; simp [he] at hll; omega
  let p := l.flatMap word
  have hpnon : p ≠ [] := hp0 hl0
  have hLP : l.toFinset = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      exact hl.2.2 T (List.mem_toFinset.mp hT)
    · simp [List.toFinset_card_of_nodup hl.1,hll]
  rw [hLP] at hplen
  have hlen : 3 ≤ p.length := by
    have hOne : ∀ T ∈ P, 1 ≤ (word T).length := by
      intro T hT
      have ho := (hw T hT).1
      by_contra! h' 
      exact ho (List.length_eq_zero_iff.mp (by omega))
    have hCount : P.card ≤ ∑ T ∈ P, (word T).length := by
      simpa using (Finset.sum_le_sum hOne :
        (∑ _ ∈ P, 1) ≤ ∑ T ∈ P, (word T).length)
    change p.length = _ at hplen
    omega
  let a := p.head hpnon
  let b := p.getLast hpnon
  have ha : a ∈ p.head? := by rw [List.head?_eq_some_head hpnon]; rfl
  have hb : b ∈ p.getLast? := by rw [List.getLast?_eq_some_getLast hpnon]; rfl
  have haU : a ∈ U := by
    obtain ⟨X,hX,hAX⟩ := hph a ha
    have he : U = X := by simpa [hlh] using hX
    exact he.symm ▸ hAX
  have hbW : b ∈ W := by
    obtain ⟨X,hX,hBX⟩ := hpt b hb
    have he : W = X := by simpa [hlt] using hX
    exact he.symm ▸ hBX
  have hstart : a::p.tail = p := List.cons_head?_tail ha
  have hr : (b::([]++[a])).IsChain G.Adj := by
    simpa using (hUW.2 a haU b hbW).symm
  have htail : p.tail.length+1 = p.length := by
    rw [← List.length_cons (a := a),hstart]
  obtain ⟨c,hc,hcL⟩ := PairPaths.cycle_of_return G a b p.tail []
    (hstart.symm ▸ hp) (hstart.symm ▸ hpn)
    (hstart.symm ▸ (show p.getLast? = some b from hb)) hr
    (by simp) (by simp) (by simp only [List.length_nil,Nat.add_zero]; omega)
  exact ⟨a,c,hc,hcL.trans ((by simpa only [List.length_nil,Nat.add_zero] using htail :
    p.tail.length + ([] : List V).length + 1 = p.length).trans hplen)⟩

#print axioms ordered_anchor_expansion
#print axioms dense_anchor_cycle
end StrongCliqueWeighted
