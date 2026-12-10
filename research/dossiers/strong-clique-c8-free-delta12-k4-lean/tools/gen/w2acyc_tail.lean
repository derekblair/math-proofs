
theorem w2a_c8 {V : Type*} {G : SimpleGraph V} (hC8 : IsC2kFree G 4)
    {z w1 w2 w3 : V} {q : Fin 4 → V} (hq : Function.Injective q)
    (hzq : ∀ i, z ≠ q i) (hw1q : ∀ i, w1 ≠ q i) (hw2q : ∀ i, w2 ≠ q i) (hw3q : ∀ i, w3 ≠ q i)
    (hz1 : z ≠ w1) (hz2 : z ≠ w2) (hz3 : z ≠ w3) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (hQ : ∀ i j, i ≠ j → G.Adj (q i) (q j))
    (a1 : G.Adj z w1) (_a2 : G.Adj z w2) (a3 : G.Adj z w3)
    (c1 : ∀ i j : Fin 4, i ≠ j → G.Adj w1 (q i) ∨ G.Adj w1 (q j))
    (c2 : ∀ i j : Fin 4, i ≠ j → G.Adj w2 (q i) ∨ G.Adj w2 (q j))
    (c3 : ∀ i j : Fin 4, i ≠ j → G.Adj w3 (q i) ∨ G.Adj w3 (q j)) : False := by
  obtain ⟨a, b, c, d, hd, h1a, h2c, h2d, h3d⟩ :=
    pick4 (fun i => G.Adj w1 (q i)) (fun i => G.Adj w2 (q i)) (fun i => G.Adj w3 (q i)) c1 c2 c3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hd
  refine c8_of_vertices hC8 (x0 := z) (x1 := w1) (x2 := q a) (x3 := q b) (x4 := q c) (x5 := w2)
    (x6 := q d) (x7 := w3) ?_ a1 h1a (hQ a b hab) (hQ b c hbc) h2c.symm h2d h3d.symm a3.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, hq.eq_iff]
  refine ⟨⟨hz1, hzq a, hzq b, hzq c, hz2, hzq d, hz3⟩, ⟨hw1q a, hw1q b, hw1q c, h12, hw1q d, h13⟩,
    ⟨hab, hac, fun h => hw2q a h.symm, had, fun h => hw3q a h.symm⟩,
    ⟨hbc, fun h => hw2q b h.symm, hbd, fun h => hw3q b h.symm⟩,
    ⟨fun h => hw2q c h.symm, hcd, fun h => hw3q c h.symm⟩, ⟨hw2q d, h23⟩,
    ⟨fun h => hw3q d h.symm, not_false, List.nodup_nil⟩⟩

end
end K4D12
