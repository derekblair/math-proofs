import MatchingCapRightP3

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

theorem cycle_of_right_edge_return (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x y z w : V × Bool)
    (hy : y.1 ∈ S) (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXW : G.Adj x w)
    (hYZ : G.Adj (mate y) (mate z)) (hYW : G.Adj y (mate w))
    (hZW : G.Adj (mate z) w ∨ G.Adj z (mate w))
    (l : ℕ) (hp : HasLen G (((S.erase y.1).erase z.1).erase w.1) x l) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length = l+5 := by
  obtain ⟨t,ht,hL⟩ := hp
  obtain ⟨r,hr,_,hrS,_⟩ := ht.exists_last
  have hS' (v : V × Bool) (hv : v ∈ x::t) :
      (v.1 ≠ y.1 ∧ v.1 ≠ z.1 ∧ v.1 ≠ w.1) ∧ v.1 ∈ S := by
    obtain ⟨hw,hh⟩ := Finset.mem_erase.mp (ht.mem_pairs v hv)
    obtain ⟨hz,hh⟩ := Finset.mem_erase.mp hh
    obtain ⟨hy,hs⟩ := Finset.mem_erase.mp hh
    exact ⟨⟨hy,hz,hw⟩,hs⟩
  obtain ⟨⟨hry,hrz,hrw⟩,hrS⟩ := hS' r (getLast?_mem_word hr)
  have noY : y ∉ x::t := fun h ↦ (hS' y h).1.1 rfl
  have noYm : mate y ∉ x::t := fun h ↦ (hS' (mate y) h).1.1 rfl
  have noZ : z ∉ x::t := fun h ↦ (hS' z h).1.2.1 rfl
  have noZm : mate z ∉ x::t := fun h ↦ (hS' (mate z) h).1.2.1 rfl
  have noW : w ∉ x::t := fun h ↦ (hS' w h).1.2.2 rfl
  have noWm : mate w ∉ x::t := fun h ↦ (hS' (mate w) h).1.2.2 rfl
  have noRm : mate r ∉ x::t := ht.last_mate_not_mem hr
  have hyM : G.Adj y (mate y) := hS.matched y.1 hy y.2
  have hzM : G.Adj z (mate z) := hS.matched z.1 hz z.2
  have hwM : G.Adj w (mate w) := hS.matched w.1 hw w.2
  have hrM : G.Adj r (mate r) := hS.matched r.1 hrS r.2
  have neq (a b : V × Bool) (h : a.1 ≠ b.1) : a ≠ b := pair_ne_of_label_ne h
  have close (q : List (V × Bool)) (hs : q.length = 4)
      (hn : q.Nodup) (hd : ∀ v ∈ q, v ∉ x::t)
      (hchain : (r::(q++[x])).IsChain G.Adj) :
      ∃ p : G.Walk x x, p.IsCycle ∧ p.length = l+5 := by
    obtain ⟨p,hp,hq⟩ := cycle_of_return G x r t q ht.adj_chain ht.nodup hr
      hchain hn hd (by omega)
    exact ⟨p,hp,by omega⟩
  rcases cross_contact_of_pair G S hS r z hrS hz hrz with h | h | h | h
  · apply close [z,mate z,mate y,y] rfl
    · simp [(mate_ne z).symm,neq z (mate y) hyz.symm,neq z y hyz.symm,
        neq (mate z) (mate y) hyz.symm,neq (mate z) y hyz.symm,mate_ne y]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,h,hzM,hYZ.symm,hyM.symm,hXY.symm]
  · rcases hZW with hh | hh
    · apply close [mate z,w,mate w,y] rfl
      · simp [neq (mate z) w hzw,neq (mate z) (mate w) hzw,
          neq (mate z) y hyz.symm,(mate_ne w).symm,neq w y hyw.symm,
          neq (mate w) y hyw.symm]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,h,hh,hwM,hYW.symm,hXY.symm]
    · apply close [mate z,z,mate w,w] rfl
      · simp [mate_ne z,neq (mate z) (mate w) hzw,neq (mate z) w hzw,
          neq z (mate w) hzw,neq z w hzw,mate_ne w]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,h,hzM.symm,hh,hwM.symm,hXW.symm]
  · rcases hZW with hh | hh
    · apply close [mate r,z,mate z,w] rfl
      · simp [neq (mate r) z hrz,neq (mate r) (mate z) hrz,neq (mate r) w hrw,
          (mate_ne z).symm,neq z w hzw,neq (mate z) w hzw]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,hrM,h,hzM,hh,hXW.symm]
    · apply close [mate r,z,mate w,w] rfl
      · simp [neq (mate r) z hrz,neq (mate r) (mate w) hrw,neq (mate r) w hrw,
          neq z (mate w) hzw,neq z w hzw,mate_ne w]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,hrM,h,hh,hwM.symm,hXW.symm]
  · apply close [mate r,mate z,mate y,y] rfl
    · simp [neq (mate r) (mate z) hrz,neq (mate r) (mate y) hry,neq (mate r) y hry,
        neq (mate z) (mate y) hyz.symm,neq (mate z) y hyz.symm,mate_ne y]
    · intro v hv
      simp at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · simp [List.isChain_cons_cons,hrM,h,hYZ.symm,hyM.symm,hXY.symm]

theorem right_edge_oriented_forces_cycle_large (G : SimpleGraph (V × Bool))
    (S : Finset V) (hS : StrongPairs G S) (k : ℕ) (hk : 4 ≤ k)
    (hc : S.card = 2*k) (ht : NoPairTriangle G S)
    (x y z w : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXW : G.Adj x w)
    (hYZ : G.Adj (mate y) (mate z)) (hYW : G.Adj y (mate w))
    (hZW : G.Adj (mate z) w ∨ G.Adj z (mate w)) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k := by
  let A := S.erase y.1
  let B := A.erase z.1
  let T := B.erase w.1
  have hzA : z.1 ∈ A := Finset.mem_erase.mpr ⟨hyz.symm,hz⟩
  have hwB : w.1 ∈ B := Finset.mem_erase.mpr
    ⟨hzw.symm,Finset.mem_erase.mpr ⟨hyw.symm,hw⟩⟩
  have hxT : x.1 ∈ T := Finset.mem_erase.mpr
    ⟨hxw,Finset.mem_erase.mpr ⟨hxz,Finset.mem_erase.mpr ⟨hxy,hx⟩⟩⟩
  have hC : T.card = 2*k-3 := by
    rw [show T.card = B.card-1 from Finset.card_erase_of_mem hwB,
      show B.card = A.card-1 from Finset.card_erase_of_mem hzA,
      show A.card = S.card-1 from Finset.card_erase_of_mem hy,hc]
    omega
  have hsub : T ⊆ S :=
    (Finset.erase_subset _ B).trans ((Finset.erase_subset _ A).trans (Finset.erase_subset _ S))
  have hp := path_from_any_endpoint_of_no_triangles G T (hS.mono hsub)
    (no_triangles_mono ht hsub) x hxT (2*k-5) (by omega) (by omega)
  obtain ⟨p,hp,hL⟩ := cycle_of_right_edge_return G S hS x y z w hy hz hw hyz hyw hzw
    hXY hXW hYZ hYW hZW _ hp
  exact ⟨p,hp,by omega⟩

/-- With three visible pairs, a right-side edge violates the forbidden
cycle hypothesis, for k≥4. This is the large part of Claim 4.6. -/
theorem no_right_fan_edge_large (G : SimpleGraph (V × Bool)) (S : Finset V) (hS : StrongPairs G S)
    (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k) (hno : ForbidsLength G (2*k))
    (x y z w : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z) (hXW : G.Adj x w)
    (hYZ : G.Adj (mate y) (mate z)) : False := by
  classical
  have ht := no_pair_triangle_of_no_cycle_large G S hS k hk hc hno
  have hYW : ¬ G.Adj (mate y) (mate w) := fun h ↦
    no_right_fan_p3_large G S hS k hk hc hno x z y w hx hz hy hw hxz hxy hxw
      hyz.symm hzw hyw hXZ hXY hXW hYZ.symm h
  have hZW : ¬ G.Adj (mate z) (mate w) := fun h ↦
    no_right_fan_p3_large G S hS k hk hc hno x y z w hx hy hz hw hxy hxz hxw
      hyz hyw hzw hXY hXZ hXW hYZ h
  have cross (a : V × Bool) (ha : a.1 ∈ S)
      (hxa : x.1 ≠ a.1) (haw : a.1 ≠ w.1) (hA : G.Adj x a)
      (hm : ¬ G.Adj (mate a) (mate w)) :
      G.Adj a (mate w) ∨ G.Adj (mate a) w := by
    have hLeft := ht x a w hx ha hw hxa hxw haw hA hXW
    rcases cross_contact_of_pair G S hS a w ha hw haw with h | h | h | h
    · exact (hLeft h).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hm h).elim
  have hyC := cross y hy hxy hyw hXY hYW
  have hzC := cross z hz hxz hzw hXZ hZW
  by_cases hyw' : G.Adj y (mate w)
  · obtain ⟨p,hp,hL⟩ := right_edge_oriented_forces_cycle_large G S hS k hk hc ht
      x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw hXY hXW hYZ hyw' hzC.symm
    exact hno ⟨x,p,hp,hL⟩
  · have hmY := hyC.resolve_left hyw'
    have hmZ : ¬ G.Adj (mate z) w := fun h ↦
      ht w (mate y) (mate z) hw hy hz hyw.symm hzw.symm hyz hmY.symm h.symm hYZ
    have hZ := hzC.resolve_right hmZ
    obtain ⟨p,hp,hL⟩ := right_edge_oriented_forces_cycle_large G S hS k hk hc ht
      x z y w hx hz hy hw hxz hxy hxw hyz.symm hzw hyw hXZ hXW hYZ.symm hZ (Or.inl hmY)
    exact hno ⟨x,p,hp,hL⟩

#print axioms no_right_fan_edge_large
end StrongCliqueWeighted.PairPaths
