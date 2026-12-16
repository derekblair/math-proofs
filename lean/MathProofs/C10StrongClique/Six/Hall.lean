import MathProofs.C10StrongClique.Six.Paths
import Mathlib.Combinatorics.Hall.Finite

/-! Five intersections give an alternating ten-cycle unless Hall's
condition fails. With sizes at least 4,3,3,3,3, its failure leaves
only two shapes. -/

namespace C10Profile.Six
open Finset SimpleGraph Common

variable {V : Type} [DecidableEq V]

theorem fault (A B C D E : Finset V) (a : 4 ≤ A.card) (b : 3 ≤ B.card) (c : 3 ≤ C.card)
    (d : 3 ≤ D.card) (f : 3 ≤ E.card)
    (bad : ∀ q : Fin 5 ↪ V, (∀ i, q i ∈ ![A,B,C,D,E] i) → False) :
    (A.card = 4 ∧ B ⊆ A ∧ C ⊆ A ∧ D ⊆ A ∧ E ⊆ A) ∨
    (∃ U : Finset V, U.card = 3 ∧ B = U ∧ C = U ∧ D = U ∧ E = U) := by
  let F : Fin 5 → Finset V := ![A,B,C,D,E]
  obtain ⟨S,h⟩ : ∃ S : Finset (Fin 5), (S.biUnion F).card < S.card := by
    by_contra! all
    obtain ⟨q,inj,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp all
    exact bad ⟨q,inj⟩ h
  let U := S.biUnion F
  have inc (i) (hi : i ∈ S) : F i ⊆ U := fun _ h => mem_biUnion.mpr ⟨_,hi,h⟩
  change U.card < S.card at h
  have n : S.card ≤ 5 := (card_le_univ _).trans (by simp)
  by_cases m : 0 ∈ S
  · have t : A ⊆ U := inc _ m
    have l := card_le_card t
    have eq : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]; omega)
    have p (i) : F i ⊆ A := (inc i (by simp [eq])).trans
      (eq_of_subset_of_card_le t (by omega)).ge
    exact .inl ⟨by omega,p 1,p 2,p 3,p 4⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have l : 3 ≤ (F i).card := by fin_cases i <;> simp [F] <;> omega
  have q := card_le_card (inc i hi)
  have sub : S ⊆ univ.erase 0 := fun z hz => mem_erase.mpr ⟨fun e => m (e ▸ hz),mem_univ _⟩
  have size : (univ.erase (0 : Fin 5)).card = 4 := by decide
  have t := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have p (i : Fin 5) (ne : i ≠ 0) (big : 3 ≤ (F i).card) : F i = U :=
    eq_of_subset_of_card_le (inc i (by simp [eq,ne])) (by omega)
  exact .inr ⟨U,by omega,p 1 (by decide) b,p 2 (by decide) c,p 3 (by decide) d,p 4 (by decide) f⟩

variable [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {R : Finset V} {x y z w t : V}

theorem four_common (e : Example G H 6) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (sx : 6 ≤ (ext H R x).card) (sy : 6 ≤ (ext H R y).card)
    (sz : 6 ≤ (ext H R z).card) (sw : 5 ≤ (ext H R w).card) :
    4 ≤ (shared G R x y).card := by
  by_contra! h
  let U := shared G R x y
  have u : U.card ≤ 3 := by unfold U; omega
  have yz : 3 ≤ (shared G R y z).card := many e.sub e.strong e.free zy.symm (gap e sy hz) sy sz
  have xz' : 3 ≤ (shared G R x z).card := many e.sub e.strong e.free xz (gap e sx hz) sx sz
  have xw := three e hx hw hy wx.symm xy.symm wy.symm sx sw sy
  have yw := three e hy hw hx wy.symm xy wx.symm sy sw sx
  have l := fence e hx hy hz xy xz.symm zy sx (by omega) (by omega) (by omega) (by omega)
  have p : shared G R x z = U := eq_of_subset_of_card_le l (by omega)
  have j := fence e hx hy hw xy wx wy sx (by omega) (by omega) (by omega) (by omega)
  have q : shared G R x w = U := eq_of_subset_of_card_le j (by omega)
  have hu : 3 ≤ U.card := by rw [← q]; exact xw
  have r : shared G R z y ⊆ U := by
    rw [flip G R z y]
    unfold U
    rw [flip G R x y]
    have b : (shared G R y x).card ≤ 3 := by rw [flip]; omega
    exact fence e hy hx hz xy.symm zy xz.symm sy (by omega) (by omega) (by omega) b
  have see : U ⊆ shared G R z w := by
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp (p.symm ▸ hv : v ∈ shared G R x z)).2,
      (mem_inter.mp (q.symm ▸ hv : v ∈ shared G R x w)).2⟩
  apply paths e hx hy hz hw xy zy xz wx wy wz (gap e sx hy) (gap e sz hy) U
    inter_subset_right Subset.rfl r (by omega) (by omega) (by omega)
  · rw [q,inter_self]; omega
  · rw [inter_eq_right.mpr see]; omega

end C10Profile.Six
