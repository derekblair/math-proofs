import URMLevelChoices

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {b n m k j : ℕ} {I : Type} [Fintype I]

theorem coded_eq {c d : Code I} (hc : indexRank c = c) (hd : indexRank d = d)
    (θ : ℚ ↪o ℚ) (h : ∀ i, scale θ (c i).val = scale unitScale (d i).val) : c = d := by
  refine hc.symm.trans ((index_congr c d ?_).trans hd)
  intro i l
  have a : scale θ (c i).val ≤ scale θ (c l).val ↔ (c i).val ≤ (c l).val :=
    (scale_mono θ).le_iff_le
  rw [h,h] at a
  exact a.symm.trans (scale_mono unitScale).le_iff_le

theorem side_eq (s : Row b n m) {a : Fin b → Bool} (e : Fin m → I)
    (c d : Code (Pins a I)) (hc : Respects a (Summary.Bits.decode s) e c)
    (hd : Respects a (Summary.Bits.decode s) e d) (θ : ℚ ↪o ℚ)
    (eq : (univ.image fun i : Pins a (Fin m) => (c (expose a e i)).val).image (scale θ) =
      (univ.image fun i : Pins a (Fin m) => (d (expose a e i)).val).image (scale unitScale)) :
    ∀ i, scale θ (c (expose a e i)).val = scale unitScale (d (expose a e i)).val := by
  rw [image_image,image_image] at eq
  refine same_values _ _ ?_ eq
  intro i l
  simp only [Function.comp_apply,scale,θ.le_iff_le,unitScale.le_iff_le,Nat.cast_le]
  change c (expose a e i) ≤ c (expose a e l) ↔ d (expose a e i) ≤ d (expose a e l)
  exact decide_eq_decide.mp ((hc i l).trans (hd i l).symm)

theorem match_pins (s : Row b n m) (a : Fin b → Bool) (ha : a = s.1) (e : Fin m → I)
    (c : Code (Pins a I)) (hc : Respects a (Summary.Bits.decode s) e c) (φ θ : ℚ ↪o ℚ)
    (h : (univ.image fun i : Pins a (Fin m) => (c (expose a e i)).val).image (scale θ) =
      readRanks s φ) :
    ∀ i : Pins a (Fin m), readPin s φ (token a i) = scale θ (c (expose a e i)).val := by
  subst a
  rw [image_image,readRanks_eq] at h
  refine same_values _ _ ?_ h.symm
  intro i l
  simp only [Function.comp_apply,scale,φ.le_iff_le,θ.le_iff_le,Nat.cast_le]
  change s.2.2.2.2 (token s.1 i) ≤ s.2.2.2.2 (token s.1 l) ↔
    c (expose s.1 e i) ≤ c (expose s.1 e l)
  rw [← pin_le,← hc,decide_eq_true_eq]

def addMoves (s : Row b n m) (c : ↥(Introduce.cells s)) :=
  pattern (Introduce.oldValues s c) {Introduce.newValue s c}

theorem add_inj (s : Row b n m) : Function.Injective (addMoves s) := by
  intro c d eq
  obtain ⟨_,ic,rc⟩ := mem_filter.mp c.property
  obtain ⟨_,id',rd⟩ := mem_filter.mp d.property
  have e := eq.trans (route_image (Introduce.oldValues s d)
    {Introduce.newValue s d} (scale_mono unitScale)).symm
  obtain ⟨θ,l,r⟩ := route_code (L := Introduce.oldValues s c) (R := {Introduce.newValue s c}) e
  have old := side_eq s some c.val d.val rc rd θ l
  rw [image_singleton,image_singleton,singleton_inj] at r
  apply Subtype.ext
  apply coded_eq ic id' θ
  intro z
  cases z with
  | inl i => exact old (.inl i)
  | inr o =>
    cases o with
    | none => exact r
    | some i => exact old (.inr i)

theorem join_inj (s : Row b n m) (t : Row b k j) :
    Function.Injective (RowJoin.visibleMerge s t) := by
  intro c d eq
  obtain ⟨_,_,ic,lc,rc⟩ := mem_filter.mp c.property
  obtain ⟨_,_,id',ld,rd⟩ := mem_filter.mp d.property
  have e := eq.trans (route_image (RowJoin.leftValues s t d)
    (RowJoin.rightValues s t d) (scale_mono unitScale)).symm
  obtain ⟨θ,l,r⟩ := route_code (L := RowJoin.leftValues s t c) (R := RowJoin.rightValues s t c) e
  have left := side_eq s Sum.inl c.val d.val lc ld θ l
  have right := side_eq t Sum.inr c.val d.val rc rd θ r
  apply Subtype.ext
  apply coded_eq ic id' θ
  rintro (i|(i|i))
  · exact left (.inl i)
  · exact left (.inr i)
  · exact right (.inr i)

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.coded_eq
#print axioms URMForestLift.Reduction.Cut.Census.side_eq
#print axioms URMForestLift.Reduction.Cut.Census.match_pins
#print axioms URMForestLift.Reduction.Cut.Census.add_inj
#print axioms URMForestLift.Reduction.Cut.Census.join_inj
