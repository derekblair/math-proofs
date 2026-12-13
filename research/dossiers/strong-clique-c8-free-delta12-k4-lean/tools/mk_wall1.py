import re
src=open('k4d13/src/K4D13/Wall1_D13.lean').read()
body=src[src.index('/-- Exterior component edge bound'):src.index('end ClassicalBridge')]
body=body.replace('h_D13','h_D12').replace('hD13','hD12').replace('_d13','_d12')
body=body.replace("  | 4 => 29\n","  | 4 => 27\n")
body=body.replace("· rw [ht4]; exact c8free_n_le_9_edges_le_29 K (by omega) hC8","· rw [ht4]; exact c8free_n_le_9_edges_le_27 K (by omega) hC8")
body=body.replace("`h_{13}(t)`","`h_{12}(t)`")
body=body.replace("private lemma exists_dense7_comp_of_t3_ge_19","theorem exists_dense7_comp_of_t3_ge_16")
body=body.replace("(h19 : 19 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :\n    ∃ U' : Finset V, U'.card = 7 ∧\n      19 ≤",
 "(h19 : 16 ≤ (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card) :\n    ∃ U' : Finset V, U'.card = 7 ∧ Disjoint U' U ∧\n      16 ≤")
body=body.replace("replace h19 : 19 ≤","replace h19 : 16 ≤")
body=body.replace("have hc₀_edges : 19 ≤","have hc₀_edges : 16 ≤")
body=body.replace("have hC_in_ge : 19 ≤","have hC_in_ge : 16 ≤")
body=body.replace("  exact ⟨U', hU'_card, hC_in_ge⟩","""  have hdisj : Disjoint U' U := Finset.disjoint_left.mpr fun v hv hvU => by
    obtain ⟨hv_del, -⟩ := (Finset.mem_filter.mp hv).2
    simp [SimpleGraph.Subgraph.deleteVerts] at hv_del
    exact hv_del hvU
  exact ⟨U', hU'_card, hdisj, hC_in_ge⟩""")
assert not re.search(r'\b19\b', body.replace('h19','')), 'leftover 19'
body=body.replace("section ClassicalBridge","section ClassicalBridge12")
body=body.replace("private lemma card_filter_avoid_le_delGraph","lemma card_filter_avoid_le_delGraph")  # card_filter_avoid_le_delGraph public
hdr=open('/workspace/k4d12_native/gen/w1_hdr.lean').read()
tail=open('/workspace/k4d12_native/gen/w1_tail.lean').read()
open('k4d12/src/K4D12/Wall1_D12.lean','w').write(hdr+body+tail)
print("written")
