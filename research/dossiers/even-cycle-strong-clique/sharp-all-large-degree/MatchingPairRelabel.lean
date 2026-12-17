import MatchingPathTerminal

namespace StrongCliqueWeighted.PairPaths

variable {W : Type*} [DecidableEq W]

def vertexFor {M : Finset (Sym2 W)} (O : MatchingOrientation M) :
    ({e // e ∈ M} × Bool) → W
  | (i,false) => O.root i
  | (i,true) => O.partner i

theorem vertexFor_mem {M : Finset (Sym2 W)} (O : MatchingOrientation M)
    (a : {e // e ∈ M} × Bool) :
    vertexFor O a ∈ a.1.val := by
  obtain ⟨i,b⟩ := a
  cases b
  · exact O.root_mem i
  · exact O.partner_mem i

theorem vertexFor_injective {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) :
    Function.Injective (vertexFor O) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hij : i = j := by
    by_contra hn
    exact O.disjoint_indices hM hn (vertexFor_mem O (i,b)) (vertexFor_mem O (j,c)) he
  subst j
  cases b <;> cases c
  · rfl
  · exact (O.root_ne_partner hM i he).elim
  · exact (O.root_ne_partner hM i he.symm).elim
  · rfl

theorem strongPairs_on_relabelled_matching {G H : SimpleGraph W}
    (hHG : H ≤ G) (hstrong : StrongSelection G H) (M : Finset (Sym2 W))
    (hM : EdgeMatching H M) (O : MatchingOrientation M) :
    StrongPairs (G.comap (vertexFor O)) Finset.univ := by
  classical
  have hm (i : {e // e ∈ M}) : H.Adj (O.root i) (O.partner i) := by
    have h := hM.1 _ i.property
    rw [O.edge_eq i] at h
    exact h
  constructor
  · intro i _ b
    cases b
    · exact hHG (hm i)
    · exact hHG (hm i).symm
  · intro i _ j _ hij
    have sep {a b : W} (ha : a ∈ i.val) (hb : b ∈ j.val) := O.disjoint_indices hM hij ha hb
    rcases hstrong (hm i) (hm j)
      (sep (O.root_mem i) (O.root_mem j)) (sep (O.root_mem i) (O.partner_mem j))
      (sep (O.partner_mem i) (O.root_mem j)) (sep (O.partner_mem i) (O.partner_mem j))
      with hh | hh | hh | hh
    · exact ⟨false,false,hh⟩
    · exact ⟨false,true,hh⟩
    · exact ⟨true,false,hh⟩
    · exact ⟨true,true,hh⟩

theorem cycle_in_ambient_of_pair_cycle {G H : SimpleGraph W}
    {M : Finset (Sym2 W)} (hM : EdgeMatching H M) (O : MatchingOrientation M) (k : ℕ)
    (hc : ∃ x, ∃ p : (G.comap (vertexFor O)).Walk x x, p.IsCycle ∧ p.length = 2*k) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  let f := SimpleGraph.Hom.comap (vertexFor O) G
  obtain ⟨x,p,hp,hl⟩ := hc
  exact ⟨f x,p.map f,(SimpleGraph.Walk.isCycle_map_iff_of_injective
    (vertexFor_injective O hM)).2 hp,by simpa using hl⟩

/-- Exact bridge from a cycle theorem in pair labels to the maximum
matching cap used by the extremal result. -/
theorem matching_card_le_of_pair_cycle {G H : SimpleGraph W}
    (hHG : H ≤ G) (hstrong : StrongSelection G H) (M : Finset (Sym2 W))
    (hM : EdgeMatching H M) (k : ℕ) (hk : 1 ≤ k)
    (hcycle : ∀ (B : SimpleGraph ({e // e ∈ M} × Bool)) (S : Finset {e // e ∈ M}),
      S.card = 2*k → StrongPairs B S →
      ∃ x, ∃ p : B.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k) :
    M.card ≤ 2*k-1 := by
  classical
  by_contra h
  have hcap : 2*k ≤ (Finset.univ : Finset {e // e ∈ M}).card := by
    simpa using (show 2*k ≤ M.card by omega)
  obtain ⟨S,hS,hkS⟩ := Finset.exists_subset_card_eq hcap
  obtain ⟨O,_⟩ := MatchingOrientation.exists_prioritized M (fun _ ↦ True)
  exact hno (cycle_in_ambient_of_pair_cycle hM O k
    (hcycle _ S hkS ((strongPairs_on_relabelled_matching hHG hstrong M hM O).mono hS)))

#print axioms matching_card_le_of_pair_cycle
end StrongCliqueWeighted.PairPaths
