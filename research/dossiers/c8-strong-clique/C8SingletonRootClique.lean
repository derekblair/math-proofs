import C8ExteriorRowStock

namespace C8Skeleton.ContactMask

open Finset Ports
open scoped BigOperators

/-- If every used contact type is a singleton and each nonadjacent pair of
candidate roots has a checked forced-bridge cycle, the actually used roots
form a clique. A finite clique-stock upper bound can then be transported
without enumerating any spoke multiplicities. -/
theorem singleton_clique_stock_bound {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin k, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (Δ bound : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (roots : Finset (Fin (2*k)))
    (single : ∀ i x, (∀ j, x ≠ c j) → H.Adj (c i) x →
      i ∈ roots ∧ contacts G c x = {i})
    (bridges : ∀ i ∈ roots, ∀ j ∈ roots, i ≠ j → adj g i.val j.val = false →
      ∃ w, cycleWitness (twoOutsideGraph g [i] [j] true) w = true)
    (arith : ∀ S : Finset (Fin (2*k)), S ⊆ roots →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → adj g i.val j.val = true) →
      (insideCand (k := k) g).card + (∑ i, restrictedStock g Δ S i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  let A := (univ : Finset (Fin (2*k))).filter fun i =>
    ∃ x, (∀ j, x ≠ c j) ∧ H.Adj (c i) x
  have active (i : Fin (2*k)) (hi : i ∈ A) :
      ∃ x, (∀ j, x ≠ c j) ∧ H.Adj (c i) x := (mem_filter.mp hi).2
  have allowed : A ⊆ roots := by
    intro i hi
    obtain ⟨x,off,e⟩ := active i hi
    exact (single i x off e).1
  have isClq : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → adj g i.val j.val = true := by
    intro i hi j hj ne
    cases v : adj g i.val j.val
    · obtain ⟨w,hw⟩ := bridges i (allowed hi) j (allowed hj) ne v
      have nc (a b : Fin (2*k)) (ab : a ≠ b) (x : V) (ox : ∀ t, x ≠ c t)
          (e : H.Adj (c a) x) : ¬ G.Adj (c b) x := by
        intro he
        have hb := (mem_contacts c x b).mpr he
        rw [(single a x ox e).2] at hb
        exact ab (mem_singleton.mp hb).symm
      obtain ha | hb := singleton_contact_cut len high c amb sub strong free i j ne v
        (fun x ox e h => nc i j ne x ox e h.symm) (nc j i ne.symm) w hw
      · obtain ⟨x,ox,e⟩ := active i hi
        exact (ha x ox e).elim
      · obtain ⟨x,ox,e⟩ := active j hj
        exact (hb x ox e).elim
    · rfl
  exact bound_from_allowed_roots g c amb hpair sub strong cover Δ bound cap A
    (fun i x off e => mem_filter.mpr ⟨mem_univ _,x,off,e⟩) (arith A allowed isClq)

#print axioms singleton_clique_stock_bound
end C8Skeleton.ContactMask
