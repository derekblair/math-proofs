namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V] {R:V→V→Prop}
theorem matched_neighbors_distinct (ring : I→List V) (i : I)
    (o a c₄ c₅ c₆ b : V)
    (hc : RingEquiv [o,a,c₄,c₅,c₆,b] (ring i))
    (h : HexIncidence R ring)
    (j k l m : I) (hji : j≠i) (hki : k≠i) (hli : l≠i) (hmi : m≠i)
    (hj : Touch (ring j) o b) (hk : Touch (ring k) o a)
    (hl : Touch (ring l) c₄ c₅) (hm : Touch (ring m) c₅ c₆)
    (jn : (ring j).length=6) (kn : (ring k).length=6)
    (ln : (ring l).length=6) (mn : (ring m).length=6) :
    j≠k ∧ j≠l ∧ j≠m ∧ k≠l ∧ k≠m ∧ l≠m := by
  have nn : (ring i).length=6 := hc.len.symm
  have pj := h.proper i j (Ne.symm hji) nn jn
  have pk := h.proper i k (Ne.symm hki) nn kn
  have pl := h.proper i l (Ne.symm hli) nn ln
  have distinct : [o,a,c₄,c₅,c₆,b].Nodup := hc.vertices.nodup_iff.mpr (h.simple i nn)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  have jo := (touch_mem _ _ _ hj).1
  have jb := (touch_mem _ _ _ hj).2
  have ka := (touch_mem _ _ _ hk).2
  have lc := (touch_mem _ _ _ hl).1
  have ld := (touch_mem _ _ _ hl).2
  have md := (touch_mem _ _ _ hm).1
  have me := (touch_mem _ _ _ hm).2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro he
    subst k
    exact proper_has_no_third _ _ o a b (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      jo ka jb distinct.1.1 distinct.1.2.2.2.2 distinct.2.1.2.2.2 pj
  · intro he
    subst l
    exact proper_has_no_third _ _ o c₄ c₅ (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      jo lc ld distinct.1.2.1 distinct.1.2.2.1 distinct.2.2.1.1 pj
  · intro he
    subst m
    exact proper_has_no_third _ _ o c₅ c₆ (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      jo md me distinct.1.2.2.1 distinct.1.2.2.2.1 distinct.2.2.2.1.1 pj
  · intro he
    subst l
    exact proper_has_no_third _ _ a c₄ c₅ (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      ka lc ld distinct.2.1.1 distinct.2.1.2.1 distinct.2.2.1.1 pk
  · intro he
    subst m
    exact proper_has_no_third _ _ a c₅ c₆ (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      ka md me distinct.2.1.2.1 distinct.2.1.2.2.1 distinct.2.2.2.1.1 pk
  · intro he
    subst m
    exact proper_has_no_third _ _ c₄ c₅ c₆ (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp)) (hc.vertices.mem_iff.mp (by simp))
      lc ld me distinct.2.2.1.1 distinct.2.2.1.2.1 distinct.2.2.2.1.1 pl


theorem matched_corner (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (ring : I→List V) (i j k l m : I) (o a c₄ c₅ c₆ b : V)
    (hc : RingEquiv [o,a,c₄,c₅,c₆,b] (ring i))
    (h : HexIncidence G.Adj ring)
    (hji : j≠i) (hki : k≠i) (hli : l≠i) (hmi : m≠i)
    (hj : Touch (ring j) o b) (hk : Touch (ring k) o a)
    (hl : Touch (ring l) c₄ c₅) (hm : Touch (ring m) c₅ c₆)
    (jn : (ring j).length=6) (kn : (ring k).length=6)
    (ln : (ring l).length=6) (mn : (ring m).length=6) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      (c.length=4 ∨ c.length=8 ∨ c.length=16) := by
  obtain ⟨hjk,hjl,hjm,hkl,hkm,hlm⟩ := matched_neighbors_distinct ring i o a c₄ c₅ c₆ b
    hc h j k l m hji hki hli hmi hj hk hl hm jn kn ln mn
  obtain ⟨l₁,l₂,l₃,d,hjv⟩ := orient_six_edge (ring j) jn b o hj.symm
  obtain ⟨e,r₁,r₂,r₃,hkv⟩ := orient_six_edge (ring k) kn o a hk
  obtain ⟨v₀,v₁,v₂,v₃,hlv⟩ := orient_six_edge (ring l) ln c₄ c₅ hl
  obtain ⟨w₀,w₁,w₂,w₃,hmv⟩ := orient_six_edge (ring m) mn c₅ c₆ hm
  have hnd : [i,j,k,l,m].Nodup := by
    simp [List.nodup_cons,Ne.symm hji,Ne.symm hki,Ne.symm hli,Ne.symm hmi,hjk,hjl,hjm,hkl,hkm,hlm]
  have hrules := h.rules [i,j,k,l,m] hnd (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact hc.len.symm
    · exact jn
    · exact kn
    · exact ln
    · exact mn)
  have H : OrientedList _ ([i,j,k,l,m].map ring) :=
    .cons hc (.cons ((ring_shift_to_front b l₁ l₂ l₃ d o).trans hjv)
      (.cons hkv (.cons hlv (.cons hmv .nil))))
  have hr := H.rules G.Adj (fun _ _ h => G.symm h) hrules
  let v : Fin 4→V := fun i => [v₀,v₁,v₂,v₃].getD i.val v₀
  let w : Fin 4→V := fun i => [w₀,w₁,w₂,w₃].getD i.val w₀
  exact oriented_opposite_hexes_to_cycle G hd o a b d e c₄ c₅ c₆ l₁ l₂ l₃ r₁ r₂ r₃ v w hr
end ChartGates
