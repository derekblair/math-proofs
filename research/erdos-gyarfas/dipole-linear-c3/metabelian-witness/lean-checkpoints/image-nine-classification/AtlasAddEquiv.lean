import ImageRestriction

namespace NineAbelian
open ImageNine

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def atFin (k : Kind) (m : Nat) (x : Fin 9) : Fin 9 :=
  ⟨atPoint k m x.val, atBound k m x.val⟩

noncomputable def actEquiv (k : Kind) (m : Nat) (h : Inv k m) : Fin 9 ≃ Fin 9 :=
  Equiv.ofBijective (atFin k m) <|
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun x y e => Fin.ext (h.2 x.val y.val x.isLt y.isLt
        (congrArg Fin.val e)), rfl⟩

/-- Turn both checked finite basis changes into an actual additive equivalence. -/
noncomputable def actualAddEquiv (U : AtlasEncoding G) (V : AtlasEncoding H)
    (hUV : U.kind = V.kind) (c d : Nat) (hc : Inv U.kind c) (hd : Inv U.kind d) :
    G ≃+ H where
  toEquiv := U.code.trans ((actEquiv U.kind c hc).trans
    ((actEquiv U.kind d hd).trans V.code.symm))
  map_add' x y := by
    apply V.code.injective
    apply Fin.ext
    change (V.code (V.code.symm (atFin U.kind d (atFin U.kind c (U.code (x+y)))))).val =
        (V.code (V.code.symm (atFin U.kind d (atFin U.kind c (U.code x))) +
          V.code.symm (atFin U.kind d (atFin U.kind c (U.code y))))).val
    rw [V.codeAdd, V.code.apply_symm_apply, V.code.apply_symm_apply, V.code.apply_symm_apply]
    change atPoint U.kind d (atPoint U.kind c (U.code (x+y)).val) =
      plus V.kind (atPoint U.kind d (atPoint U.kind c (U.code x).val))
        (atPoint U.kind d (atPoint U.kind c (U.code y).val))
    rw [U.codeAdd, encodedAdditive U.kind c hc.1 _ _ (U.code x).isLt (U.code y).isLt,
      encodedAdditive U.kind d hd.1 _ _ (atBound _ _ _) (atBound _ _ _),hUV]

theorem actual_readout (U : AtlasEncoding G) (V : AtlasEncoding H)
    (hUV : U.kind = V.kind) (c d : Nat) (hc : Inv U.kind c) (hd : Inv U.kind d)
    (z : G) :
    (V.code (actualAddEquiv U V hUV c d hc hd z)).val =
      atPoint U.kind d (atPoint U.kind c (U.code z).val) := by
  change (V.code (V.code.symm (atFin U.kind d (atFin U.kind c (U.code z))))).val = _
  rw [V.code.apply_symm_apply]
  rfl

structure RealNormalized (V : AtlasEncoding H) (M : G ≃+ G) (a b : G) where
  e : G ≃+ H
  action : Nat
  left : Nat
  right : Nat
  member : (action,left,right) ∈ allReps V.kind
  intertwine : ∀ z, (V.code (e (M z))).val =
    atPoint V.kind action (V.code (e z)).val
  imageLeft : (V.code (e a)).val = left
  imageRight : (V.code (e b)).val = right

theorem actual_normalized_kind (U : AtlasEncoding G) (V : AtlasEncoding H)
    (hUV : U.kind = V.kind) (M : G ≃+ G) (a b : G)
    (hneg : ∃ z, M z ≠ -z) (hab : a ≠ b) :
    Nonempty (RealNormalized V M a b) := by
  obtain ⟨n,l,r,c,d,hmem,hc,hd,hconj,hcent,hl,hr⟩ := U.normalizeAuto M hneg a b hab
  let e := actualAddEquiv U V hUV c d hc hd
  refine ⟨⟨e,n,l,r,hUV ▸ hmem,?_,?_,?_⟩⟩
  · intro z
    rw [actual_readout, actual_readout, hconj z, hcent _ (atBound _ _ _),hUV]
  · rwa [actual_readout]
  · rwa [actual_readout]

theorem actual_normalized_order_nine (h9 : Nat.card G = 9) (M : G ≃+ G) (a b : G)
    (hneg : ∃ z, M z ≠ -z) (hab : a ≠ b) :
    Nonempty (RealNormalized cyclicEncoding M a b) ∨
      Nonempty (RealNormalized elementaryEncoding M a b) := by
  obtain ⟨U⟩ := card_nine_encoding h9
  cases h : U.kind with
  | cyc => exact Or.inl (actual_normalized_kind U cyclicEncoding h M a b hneg hab)
  | elm => exact Or.inr (actual_normalized_kind U elementaryEncoding h M a b hneg hab)

#print axioms actualAddEquiv
#print axioms actual_normalized_order_nine
end NineAbelian
