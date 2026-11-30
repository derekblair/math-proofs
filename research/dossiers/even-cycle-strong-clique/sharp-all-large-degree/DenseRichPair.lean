import DensePortCycle
import GainHundredRichIndex


namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A core with capped missing degrees bounds the number of rich light matching pairs
without assuming that a small set hits every missing core edge. -/
theorem dense_rich_pair_bound (G J : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel J.Adj] (hJG : J ≤ G)
    (M : Finset (Sym2 V)) (hM : EdgeMatching J M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (k l D : ℕ)
    (hv : A.card+l+1 = 2*k)
    (hno : ¬∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 2*k)
    (hcap : ∀ a ∈ A.image O.root,
      ((A.image O.root).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hRich : 2*(l/3+1) ≤ A.card/2+1)
    (hRoot : 2*(l/3+1)+(3*(l/3+1)-(l+1)) ≤ A.card)
    (hBlock : 4*D+3+(l/3+1)+(3*(l/3+1)-(l+1)) ≤ A.card) :
    let B := (Finset.univ : Finset {e // e ∈ M}) \ A
    let P := fun p : V ↦ A.card/2 < ((A.image O.partner).filter (G.Adj p)).card
    (B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ l/3 := by
  classical
  let I := A.image O.root
  let U := A.image O.partner
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let R := B.image O.root ∪ B.image O.partner
  let P := fun p : V ↦ A.card/2 < (U.filter (G.Adj p)).card
  have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM)
  have hIU : Disjoint I U := by
    rw [Finset.disjoint_left]
    intro z hzI hzU
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hzI
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hzU
    exact O.root_ne_any_partner hM i j (hi.trans hj.symm)
  have hBR : ∀ x ∈ R, ∃ i, i ∉ A ∧ x ∈ i.val := by
    intro x hx
    rcases Finset.mem_union.mp hx with hr | hp
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨i,(Finset.mem_sdiff.mp hi).2,O.root_mem i⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨i,(Finset.mem_sdiff.mp hi).2,O.partner_mem i⟩
  have hIR : Disjoint I R := by
    rw [Finset.disjoint_left]
    intro x hI hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨j,hj,hEdge⟩ := hBR _ hR
    exact O.disjoint_indices hM (i := i) (j := j) (fun he ↦ hj (he ▸ hi)) (O.root_mem i) hEdge rfl
  have hUR : Disjoint U R := by
    rw [Finset.disjoint_left]
    intro x hU hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j,hj,hEdge⟩ := hBR _ hR
    exact O.disjoint_indices hM (i := i) (j := j) (fun he ↦ hj (he ▸ hi)) (O.partner_mem i) hEdge rfl
  obtain ⟨ports,hpR,hpP,hcp⟩ := O.rich_port_set hM B P
  by_cases hA : A.Nonempty
  · obtain ⟨i,hi⟩ := hA
    obtain ⟨mate,hm⟩ := O.exists_mate_map hM (O.root i)
    have hMate : ∀ a ∈ I, mate a ∈ U := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      rw [hm]
      exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    have hInj : ∀ a ∈ I, ∀ b ∈ I, mate a = mate b → a = b := by
      intro a ha b hb hh
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hb
      rw [hm,hm] at hh
      exact congrArg O.root (O.partner_injective hM hh)
    have hAdj : ∀ a ∈ I, G.Adj a (mate a) := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      rw [hm]
      have hj := hM.1 j.val j.property
      rw [O.edge_eq j] at hj
      exact hJG hj
    have hPRich : ∀ p ∈ ports, I.card/2 < (I.filter (fun a ↦ G.Adj (mate a) p)).card := by
      intro p hp
      rw [hIC,O.mate_filter_card hM A mate hm (fun u ↦ G.Adj u p)]
      have he : U.filter (fun u ↦ G.Adj u p) = U.filter (G.Adj p) := by
        ext u
        exact ⟨fun hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2.symm⟩,
          fun hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2.symm⟩⟩
      rw [he]
      exact hpP p hp
    change (B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ l/3
    rw [← hcp]
    by_contra hh
    let m := l/3+1
    let j := 3*m-(l+1)
    obtain ⟨Q,hQ,hQC⟩ := Finset.exists_subset_card_eq
      (show m ≤ ports.card by dsimp [m]; omega)
    let pool := fun p : V ↦ I.filter (fun a ↦ G.Adj (mate a) p)
    have hQL : Q.toList.length = m := by simp [hQC]
    have hS : ∀ p ∈ Q.toList, 2*Q.toList.length ≤ (pool p).card := by
      intro p hp
      have hh := hPRich p (hQ (Finset.mem_toList.mp hp))
      rw [hIC] at hh
      rw [hQL]
      change A.card/2 < (pool p).card at hh
      exact hRich.trans (by omega)
    obtain ⟨a,c,hcyc,hLen⟩ := dense_cycle_from_rich_ports G I U R mate hIU hIR hUR
      hMate hInj hAdj D j hcap Q.toList (Finset.nodup_toList _)
      (fun _ hp ↦ hpR (hQ (Finset.mem_toList.mp hp))) pool
      (fun p _ a ha ↦ Finset.mem_filter.mp ha) hS
      (by rw [hQL,hIC]; exact hRoot) (by rw [hQL,hIC]; exact hBlock)
    apply hno
    refine ⟨a,c,hcyc,?_⟩
    rw [hLen,hIC,hQL]
    dsimp [j,m]
    omega
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [he]

#print axioms dense_rich_pair_bound
end StrongCliqueWeighted
