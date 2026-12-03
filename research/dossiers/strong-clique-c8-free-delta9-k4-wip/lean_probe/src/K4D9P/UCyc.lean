module

public import K4D9P.World

/-!
K4D9P.UCyc — the U-only 4-connector rule of ext43 (PROOF §N 3; bridge item B1, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.UCyc for phase B1; native, Neon review
pending). Mathlib.
`closesU F m`: some cyclic order o of U has connector bounds rB(o_i, o_{i+1}) which, sorted, satisfy r_(i) ≥ i + 1.
`closesU_sound`: in the U-only setting `HypU` (n ≥ m), closesU F m = true is impossible: greedy picks distinct connectors
a_i and o₀ a₀ o₁ a₁ o₂ a₂ o₃ a₃ is a C8.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu : Nat → V}
  {F : List (Nat × Nat)} {m : List Nat}

def uOrders : List (List Nat) := [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]

def cycPairs (o : List Nat) : List (Nat × Nat) :=
  [(o.getD 0 0, o.getD 1 0), (o.getD 1 0, o.getD 2 0), (o.getD 2 0, o.getD 3 0), (o.getD 3 0, o.getD 0 0)]

def kU (F : List (Nat × Nat)) (m : List Nat) (p : Nat × Nat) : Nat := rB F m p.1 p.2

def closesU (F : List (Nat × Nat)) (m : List Nat) : Bool :=
  uOrders.any fun o => decide (1 ≤ slack1 (sortN ((cycPairs o).map (kU F m))))

/-- the C8 from a 4-cycle of U with four distinct connectors -/
theorem c8_ucyc (H : HypU G C uu F m) (x0 x1 x2 x3 : Nat) (hx : x0 < 4 ∧ x1 < 4 ∧ x2 < 4 ∧ x3 < 4)
    (hd : [x0, x1, x2, x3].Nodup) (c : Nat × Nat → V)
    (hc : ∀ p ∈ cycPairs [x0, x1, x2, x3], c p ∈ XS G uu p.1 p.2)
    (hci : ∀ p ∈ cycPairs [x0, x1, x2, x3], ∀ p' ∈ cycPairs [x0, x1, x2, x3], c p = c p' → p = p') : False := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨d01, d02, d03⟩, ⟨d12, d13⟩, d23, -⟩ := hd
  simp only [cycPairs, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hc hci
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have u_ne : ∀ a b, a < 4 → b < 4 → a ≠ b → uu a ≠ uu b := fun a b ha hb hab e => hab (H.uinj a ha b hb e)
  have cu : ∀ x y z, z ∈ XS G uu x y → ∀ w < 4, z ≠ uu w := fun x y z h => XS_U x y z h
  have cc : ∀ (p p' : Nat × Nat), c p = c p' → (c p = c p' → p = p') → p ≠ p' → False := fun p p' e h hn => hn (h e)
  obtain ⟨⟨_, i01, i02, i03⟩, ⟨i10, _, i12, i13⟩, ⟨i20, i21, _, i23⟩, ⟨i30, i31, i32, _⟩⟩ := hci
  apply H.free
  apply c8_list G (uu x0) (c (x0, x1)) (uu x1) (c (x1, x2)) (uu x2) (c (x2, x3)) (uu x3) (c (x3, x0))
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨(cu _ _ _ c0 x0 h0).symm, u_ne _ _ h0 h1 d01, (cu _ _ _ c1 x0 h0).symm, u_ne _ _ h0 h2 d02,
      (cu _ _ _ c2 x0 h0).symm, u_ne _ _ h0 h3 d03, (cu _ _ _ c3 x0 h0).symm⟩,
      ⟨cu _ _ _ c0 x1 h1, fun e => cc _ _ e i01 (by simp; omega), cu _ _ _ c0 x2 h2,
        fun e => cc _ _ e i02 (by simp; omega), cu _ _ _ c0 x3 h3, fun e => cc _ _ e i03 (by simp; omega)⟩,
      ⟨(cu _ _ _ c1 x1 h1).symm, u_ne _ _ h1 h2 d12, (cu _ _ _ c2 x1 h1).symm, u_ne _ _ h1 h3 d13,
        (cu _ _ _ c3 x1 h1).symm⟩,
      ⟨cu _ _ _ c1 x2 h2, fun e => cc _ _ e i12 (by simp; omega), cu _ _ _ c1 x3 h3,
        fun e => cc _ _ e i13 (by simp; omega)⟩,
      ⟨(cu _ _ _ c2 x2 h2).symm, u_ne _ _ h2 h3 d23, (cu _ _ _ c3 x2 h2).symm⟩,
      ⟨cu _ _ _ c2 x3 h3, fun e => cc _ _ e i23 (by simp; omega)⟩, (cu _ _ _ c3 x3 h3).symm, by simp⟩
  · exact (XS_adj _ _ _ c0).1
  · exact (XS_adj _ _ _ c0).2
  · exact (XS_adj _ _ _ c1).1
  · exact (XS_adj _ _ _ c1).2
  · exact (XS_adj _ _ _ c2).1
  · exact (XS_adj _ _ _ c2).2
  · exact (XS_adj _ _ _ c3).1
  · exact (XS_adj _ _ _ c3).2

theorem closesU_sound (H : HypU G C uu F m) (v0 : V) (h : closesU F m = true) : False := by
  obtain ⟨o, ho, hs⟩ := List.any_eq_true.1 h
  simp only [decide_eq_true_eq] at hs
  have hmap := map_sortBy (kU F m) (cycPairs o)
  have hperm := sortBy_perm (kU F m) (cycPairs o)
  simp only [uOrders, List.mem_cons, List.not_mem_nil, or_false] at ho
  have hgen : ∀ x0 x1 x2 x3, o = [x0, x1, x2, x3] → x0 < 4 ∧ x1 < 4 ∧ x2 < 4 ∧ x3 < 4 →
      [x0, x1, x2, x3].Nodup → (cycPairs o).Nodup → False := by
    intro x0 x1 x2 x3 hox hx hd hpnd
    have hlt : ∀ p ∈ cycPairs o, p.1 < 4 ∧ p.2 < 4 ∧ p.1 ≠ p.2 := by
      subst hox
      obtain ⟨h0, h1, h2, h3⟩ := hx
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      simp only [cycPairs, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl) <;> simp <;> omega
    obtain ⟨c, hc1, hc2⟩ := greedy v0 (fun p => XS G uu p.1 p.2) (sortBy (kU F m) (cycPairs o)) ∅
      (hperm.nodup_iff.2 hpnd) (by
        intro j hj
        have hj' : j < (sortN ((cycPairs o).map (kU F m))).length := by rw [← hmap]; simpa using hj
        have hb := slack1_ge _ 0 hs j hj'
        have e2 := congrArg (fun l => l[j]?) hmap
        simp only [List.getElem?_map] at e2
        rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at e2
        simp only [Option.map_some, Option.some.injEq] at e2
        have hm : (sortBy (kU F m) (cycPairs o))[j] ∈ cycPairs o := hperm.subset (List.getElem_mem hj)
        have := XS_rB H _ _ (hlt _ hm).1 (hlt _ hm).2.1 (hlt _ hm).2.2
        simp only [card_empty]
        have hk : (kU F m) (sortBy (kU F m) (cycPairs o))[j] = rB F m (sortBy (kU F m) (cycPairs o))[j].1
          (sortBy (kU F m) (cycPairs o))[j].2 := rfl
        omega)
    subst hox
    exact c8_ucyc H x0 x1 x2 x3 hx hd c (fun p hp => (hc1 p (hperm.symm.subset hp)).1)
      (fun p hp p' hp' e => hc2 p (hperm.symm.subset hp) p' (hperm.symm.subset hp') e)
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgen 0 1 2 3 rfl (by decide) (by decide) (by decide)
  · exact hgen 0 1 3 2 rfl (by decide) (by decide) (by decide)
  · exact hgen 0 2 1 3 rfl (by decide) (by decide) (by decide)
  · exact hgen 0 2 3 1 rfl (by decide) (by decide) (by decide)
  · exact hgen 0 3 1 2 rfl (by decide) (by decide) (by decide)
  · exact hgen 0 3 2 1 rfl (by decide) (by decide) (by decide)

end K4D9P
end
