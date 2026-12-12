import MatchingCycleGlue

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

def ForbidsLength (G : SimpleGraph (V × Bool)) (l : ℕ) : Prop :=
  ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = l

theorem leftP3_forces_cycle_large (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k)
    (x y z w : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S) (hw : w.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hxw : x.1 ≠ w.1)
    (hyz : y.1 ≠ z.1) (hyw : y.1 ≠ w.1) (hzw : z.1 ≠ w.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z) (hXW : G.Adj x w)
    (hYZ : G.Adj y z) (hZW : G.Adj z w) :
    ∃ p : G.Walk w w, p.IsCycle ∧ p.length = 2*k := by
  let A := S.erase x.1
  let B := A.erase y.1
  let T := B.erase z.1
  have hyA : y.1 ∈ A := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hzB : z.1 ∈ B := Finset.mem_erase.mpr
    ⟨hyz.symm,Finset.mem_erase.mpr ⟨hxz.symm,hz⟩⟩
  have hwT : w.1 ∈ T := Finset.mem_erase.mpr
    ⟨hzw.symm,Finset.mem_erase.mpr ⟨hyw.symm,Finset.mem_erase.mpr ⟨hxw.symm,hw⟩⟩⟩
  have hC : T.card = 2*k-3 := by
    rw [show T.card = B.card-1 from Finset.card_erase_of_mem hzB,
      show B.card = A.card-1 from Finset.card_erase_of_mem hyA,
      show A.card = S.card-1 from Finset.card_erase_of_mem hx,hc]
    omega
  have hsub : T ⊆ S :=
    (Finset.erase_subset _ B).trans ((Finset.erase_subset _ A).trans (Finset.erase_subset _ S))
  have hp := long_path_from_any_endpoint G T (hS.mono hsub) w hwT (2*k-4) (by omega) (by omega)
  obtain ⟨p,hp,hL⟩ := cycle_of_left_fan_P3 G S hS x y z w hx hy hz hxy hxz hyz
    hXY hXZ hXW hYZ hZW _ hp
  exact ⟨p,hp,by omega⟩

/-- Claim 4.4 for k≥4: any triangle on three distinct pair labels
forces the forbidden even length, using both orientations of the
triangle to force the two endpoint contacts. -/
theorem left_triangle_forces_cycle_large (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (k : ℕ) (hk : 4 ≤ k) (hc : S.card = 2*k)
    (x y z : V × Bool) (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (hXY : G.Adj x y) (hXZ : G.Adj x z) (hYZ : G.Adj y z) :
    ¬ ForbidsLength G (2*k) := by
  intro hno
  let A := S.erase x.1
  let T := A.erase y.1
  have hyA : y.1 ∈ A := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
  have hzT : z.1 ∈ T := Finset.mem_erase.mpr
    ⟨hyz.symm,Finset.mem_erase.mpr ⟨hxz.symm,hz⟩⟩
  have hC : T.card = 2*k-2 := by
    rw [show T.card = A.card-1 from Finset.card_erase_of_mem hyA,
      show A.card = S.card-1 from Finset.card_erase_of_mem hx,hc]
    omega
  have hsub : T ⊆ S := (Finset.erase_subset _ A).trans (Finset.erase_subset _ S)
  obtain ⟨t,ht,htL⟩ := long_path_from_any_endpoint G T (hS.mono hsub) z hzT
    (2*k-4) (by omega) (by omega)
  obtain ⟨r,hr,_,hrT,hrz⟩ := ht.exists_last
  have hrS : r.1 ∈ S := hsub hrT
  have hrX : r.1 ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrT).2).1
  have hrY : r.1 ≠ y.1 := (Finset.mem_erase.mp hrT).1
  have hrM : G.Adj r (mate r) := hS.matched r.1 hrS r.2
  have hnoV (v : V × Bool) (hv : v.1 = x.1 ∨ v.1 = y.1) : v ∉ z::t := by
    intro hv'
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp (ht.mem_pairs v hv')
    exact hv.elim (Finset.mem_erase.mp h2).1 h1
  have noRM : mate r ∉ z::t := ht.last_mate_not_mem hr
  have close (q : List (V × Bool)) (hq : q.length = 3)
      (hN : q.Nodup) (hD : ∀ v ∈ q, v ∉ z::t)
      (hA : (r::(q++[z])).IsChain G.Adj) : False := by
    obtain ⟨p,hp,hL⟩ := cycle_of_return G z r t q ht.adj_chain ht.nodup hr hA hN hD (by omega)
    exact hno ⟨z,p,hp,by omega⟩
  have pair_ne (a b : V × Bool) (h : a.1 ≠ b.1) : a ≠ b :=
    fun he ↦ h (congrArg Prod.fst he)
  have force (a b : V × Bool) (ha : a.1 ∈ S)
      (hab : a.1 ≠ b.1) (hra : r.1 ≠ a.1) (hrb : r.1 ≠ b.1)
      (hA : G.Adj a z) (hB : G.Adj b z) (hAB : G.Adj a b)
      (noA : a ∉ z::t) (noAM : mate a ∉ z::t) (noB : b ∉ z::t) :
      G.Adj r a := by
    have haM : G.Adj a (mate a) := hS.matched a.1 ha a.2
    rcases cross_contact_of_pair G S hS r a hrS ha hra with hh | hh | hh | hh
    · exact hh
    · exfalso
      apply close [mate a,a,b] rfl
      · simp [mate_ne a,pair_ne (mate a) b hab,pair_ne a b hab]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,hh,haM.symm,hAB,hB]
    · exfalso
      apply close [mate r,a,b] rfl
      · simp [pair_ne (mate r) a hra,pair_ne (mate r) b hrb,pair_ne a b hab]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,hrM,hh,hAB,hB]
    · exfalso
      apply close [mate r,mate a,a] rfl
      · simp [pair_ne (mate r) (mate a) hra,pair_ne (mate r) a hra,mate_ne a]
      · intro v hv
        simp at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      · simp [List.isChain_cons_cons,hrM,hh,haM.symm,hA]
  have hrx := force x y hx hxy hrX hrY hXZ hYZ hXY
    (hnoV x (Or.inl rfl)) (hnoV (mate x) (Or.inl rfl)) (hnoV y (Or.inr rfl))
  have hry := force y x hy hxy.symm hrY hrX hYZ hXZ hXY.symm
    (hnoV y (Or.inr rfl)) (hnoV (mate y) (Or.inr rfl)) (hnoV x (Or.inl rfl))
  obtain ⟨p,hp,hpL⟩ := leftP3_forces_cycle_large G S hS k hk hc x r y z hx hrS hy hz
    hrX.symm hxy hxz hrY hrz.symm hyz hrx.symm hXY hXZ hry hYZ
  exact hno ⟨z,p,hp,hpL⟩

#print axioms left_triangle_forces_cycle_large
end StrongCliqueWeighted.PairPaths
