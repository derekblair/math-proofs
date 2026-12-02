import Mathproofs.Combinatorics.TournamentHallRepair

/-! The exact last eight-leaf order-18 pattern in a near-regular host. -/

namespace Sumner.HallRepair

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem card_large_after_avoiding (D F : Finset V) :
    D.card ≤ (D \ F).card + F.card :=
  Finset.card_le_card_sdiff_add_card

private theorem card_large_after_avoiding_self (D F : Finset V) {x : V}
    (hxF : x ∈ F) (hxD : x ∉ D) :
    D.card + 1 ≤ (D \ F).card + F.card := by
  have he : D \ F.erase x = D \ F := by
    ext z
    by_cases hz : z = x
    · subst z
      simp [Finset.mem_sdiff, hxD]
    · simp [Finset.mem_sdiff, Finset.mem_erase, hz]
  have h := card_large_after_avoiding D (F.erase x)
  rw [he, Finset.card_erase_of_mem hxF] at h
  have hp := Finset.card_pos.mpr ⟨x, hxF⟩
  omega

private theorem pickOut (F : Finset V) (v : V)
    (h : F.card < (outPool A Finset.univ v).card) :
    ∃ z, z ∉ F ∧ A v z := by
  obtain ⟨z, hz, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨z, hF, (Finset.mem_filter.mp hz).2⟩

private theorem pickIn (F : Finset V) (v : V)
    (h : F.card < (inPool A Finset.univ v).card) :
    ∃ z, z ∉ F ∧ A z v := by
  obtain ⟨z, hz, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨z, hF, (Finset.mem_filter.mp hz).2⟩

/-- Any tournament on 34 vertices has a vertex of outdegree at least 17. -/
theorem exists_outdegree17 (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34) :
    ∃ z, 17 ≤ (outPool A Finset.univ z).card := by
  letI : DecidableRel (fun x y : V => A y x) := fun x y => ‹DecidableRel A› y x
  have TR : Tournament (fun x y => A y x) :=
    ⟨T.irrefl, fun h => (T.complete h).symm, fun h => T.asymm h⟩
  by_contra h
  have hd : ∀ z ∈ (Finset.univ : Finset V),
      (inPool (fun x y => A y x) Finset.univ z).card ≤ 16 := by
    intro z _
    change (outPool A Finset.univ z).card ≤ 16
    have hz : ¬ 17 ≤ (outPool A Finset.univ z).card := fun hh => h ⟨z, hh⟩
    omega
  have hc := card_le_twice_add_one (fun x y => A y x) TR Finset.univ 16 hd
  omega

/-- The ordered torso vertices are original vertices 3,2,1,0,9,10,11,12.
    The hub with incoming leaves joins v0; the hub with outgoing leaves joins v7. -/
structure L8Torso where
  v0 : V
  v1 : V
  v2 : V
  v3 : V
  v4 : V
  v5 : V
  v6 : V
  v7 : V
  distinct : ({v7,v6,v5,v4,v3,v2,v1,v0} : Finset V).card = 8
  e01 : A v0 v1
  e12 : A v1 v2
  e32 : A v3 v2
  e34 : A v3 v4
  e54 : A v5 v4
  e56 : A v5 v6
  e67 : A v6 v7
  anchor : 17 ≤ (outPool A Finset.univ v0).card

def L8Torso.seats (C : L8Torso A) : Finset V :=
  {C.v7,C.v6,C.v5,C.v4,C.v3,C.v2,C.v1,C.v0}

theorem exists_L8_torso (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34)
    (hIn : ∀ z, 15 ≤ (inPool A Finset.univ z).card)
    (hOut : ∀ z, 15 ≤ (outPool A Finset.univ z).card) :
    Nonempty (L8Torso A) := by
  obtain ⟨v0, hv0⟩ := exists_outdegree17 A T hV
  let R0 : Finset V := {v0}
  have c0 : R0.card = 1 := by simp [R0]
  obtain ⟨v1, f1, e01⟩ := pickOut A R0 v0 (by have := hOut v0; omega)
  let R1 := insert v1 R0
  have c1 : R1.card = 2 := by
    change (insert v1 R0).card = 2
    rw [Finset.card_insert_of_notMem f1, c0]
  obtain ⟨v2, f2, e12⟩ := pickOut A R1 v1 (by have := hOut v1; omega)
  let R2 := insert v2 R1
  have c2 : R2.card = 3 := by
    change (insert v2 R1).card = 3
    rw [Finset.card_insert_of_notMem f2, c1]
  obtain ⟨v3, f3, e32⟩ := pickIn A R2 v2 (by have := hIn v2; omega)
  let R3 := insert v3 R2
  have c3 : R3.card = 4 := by
    change (insert v3 R2).card = 4
    rw [Finset.card_insert_of_notMem f3, c2]
  obtain ⟨v4, f4, e34⟩ := pickOut A R3 v3 (by have := hOut v3; omega)
  let R4 := insert v4 R3
  have c4 : R4.card = 5 := by
    change (insert v4 R3).card = 5
    rw [Finset.card_insert_of_notMem f4, c3]
  obtain ⟨v5, f5, e54⟩ := pickIn A R4 v4 (by have := hIn v4; omega)
  let R5 := insert v5 R4
  have c5 : R5.card = 6 := by
    change (insert v5 R4).card = 6
    rw [Finset.card_insert_of_notMem f5, c4]
  obtain ⟨v6, f6, e56⟩ := pickOut A R5 v5 (by have := hOut v5; omega)
  let R6 := insert v6 R5
  have c6 : R6.card = 7 := by
    change (insert v6 R5).card = 7
    rw [Finset.card_insert_of_notMem f6, c5]
  obtain ⟨v7, f7, e67⟩ := pickOut A R6 v6 (by have := hOut v6; omega)
  let R7 := insert v7 R6
  have c7 : R7.card = 8 := by
    change (insert v7 R6).card = 8
    rw [Finset.card_insert_of_notMem f7, c6]
  exact ⟨⟨v0,v1,v2,v3,v4,v5,v6,v7,c7,e01,e12,e32,e34,e54,e56,e67,hv0⟩⟩

/-- A grouped embedding of all 18 vertices: eight distinct torso seats,
    two additional hubs, and two disjoint four-element leaf sets. -/
structure L8Placement where
  torso : L8Torso A
  inward : V
  outward : V
  inward_fresh : inward ∉ torso.seats
  outward_fresh : outward ∉ torso.seats
  hubs_ne : inward ≠ outward
  inward_arc : A torso.v0 inward
  outward_arc : A outward torso.v7
  incomingLeaves : Finset V
  outgoingLeaves : Finset V
  incoming_card : incomingLeaves.card = 4
  outgoing_card : outgoingLeaves.card = 4
  leaves_disjoint : Disjoint incomingLeaves outgoingLeaves
  in_clear : ∀ z ∈ incomingLeaves,
    z ∉ torso.seats ∧ z ≠ inward ∧ z ≠ outward ∧ A z inward
  out_clear : ∀ z ∈ outgoingLeaves,
    z ∉ torso.seats ∧ z ≠ inward ∧ z ≠ outward ∧ A outward z

/-- Near-regular host case of the final order-18 leaf-eight witness. -/
theorem exists_L8_placement (T : Tournament A)
    (hV : (Finset.univ : Finset V).card = 34)
    (hIn : ∀ z, 15 ≤ (inPool A Finset.univ z).card)
    (hOut : ∀ z, 15 ≤ (outPool A Finset.univ z).card) :
    Nonempty (L8Placement A) := by
  obtain ⟨C⟩ := exists_L8_torso A T hV hIn hOut
  let R := C.seats
  have cR : R.card = 8 := C.distinct
  have hv0 : C.v0 ∈ R := by simp [R,L8Torso.seats]
  obtain ⟨y, hyR, hyArc⟩ := pickIn A R C.v7 (by have := hIn C.v7; omega)
  let F := insert y R
  have cF : F.card = 9 := by
    change (insert y R).card = 9
    rw [Finset.card_insert_of_notMem hyR, cR]
  have hyF : y ∈ F := Finset.mem_insert_self _ _
  have hvF : C.v0 ∈ F := Finset.mem_insert_of_mem hv0
  let U : Finset V := Finset.univ \ F
  let S := outPool A U y
  let X := outPool A U C.v0
  have pool_out (v : V) : outPool A U v = outPool A Finset.univ v \ F := by
    ext z
    simp only [outPool, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact and_comm _ _
  have pool_in (v : V) : inPool A U v = inPool A Finset.univ v \ F := by
    ext z
    simp only [inPool, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact and_comm _ _
  have hX : X ⊆ U := by
    intro z hz
    exact (Finset.mem_filter.mp hz).1
  have hq : 7 ≤ S.card := by
    have hn : y ∉ outPool A Finset.univ y :=
      fun h => T.irrefl y (Finset.mem_filter.mp h).2
    have hb := card_large_after_avoiding_self (outPool A Finset.univ y) F hyF hn
    rw [← pool_out y] at hb
    change (outPool A Finset.univ y).card + 1 ≤ S.card + F.card at hb
    have hh := hOut y
    omega
  have hcX : 9 ≤ X.card := by
    have hn : C.v0 ∉ outPool A Finset.univ C.v0 :=
      fun h => T.irrefl C.v0 (Finset.mem_filter.mp h).2
    have hb := card_large_after_avoiding_self (outPool A Finset.univ C.v0) F hvF hn
    rw [← pool_out C.v0] at hb
    change (outPool A Finset.univ C.v0).card + 1 ≤ X.card + F.card at hb
    have hh := C.anchor
    omega
  have hxOut : ∀ x ∈ X, 4 ≤ (S.erase x).card := by
    intro x _
    by_cases hm : x ∈ S
    · rw [Finset.card_erase_of_mem hm]
      omega
    · rw [Finset.erase_eq_of_notMem hm]
      omega
  have hxIn : ∀ x ∈ X, 4 ≤ (inPool A U x).card := by
    intro x _
    have h := card_large_after_avoiding (inPool A Finset.univ x) F
    rw [← pool_in x] at h
    have hh := hIn x
    omega
  obtain ⟨x, hx, P, Q, hP, hQ, hPc, hQc, hPQ⟩ :=
    exists_two_hub_selection A T U S X 4 4 hX (by omega) (by omega) hxOut hxIn
  have outside (z : V) (hz : z ∈ U) : z ≠ y ∧ z ∉ R := by
    have hf := (Finset.mem_sdiff.mp hz).2
    exact ⟨fun e => hf (Finset.mem_insert.mpr (Or.inl e)),
      fun h => hf (Finset.mem_insert_of_mem h)⟩
  have hxU := outside x (hX hx)
  refine ⟨⟨C,x,y,hxU.2,hyR,hxU.1,(Finset.mem_filter.mp hx).2,hyArc,
    Q,P,hQc,hPc,hPQ.symm,?_,?_⟩⟩
  · intro z hz
    have hzP := Finset.mem_filter.mp (hQ hz)
    have hzU := outside z hzP.1
    exact ⟨hzU.2,fun e => T.irrefl x (e ▸ hzP.2),hzU.1,hzP.2⟩
  · intro z hz
    have hzP := Finset.mem_erase.mp (hP hz)
    have hzS := Finset.mem_filter.mp hzP.2
    have hzU := outside z hzS.1
    exact ⟨hzU.2,hzP.1,hzU.1,hzS.2⟩

#print axioms Sumner.HallRepair.exists_outdegree17
#print axioms Sumner.HallRepair.exists_L8_torso
#print axioms Sumner.HallRepair.exists_L8_placement

end Sumner.HallRepair
