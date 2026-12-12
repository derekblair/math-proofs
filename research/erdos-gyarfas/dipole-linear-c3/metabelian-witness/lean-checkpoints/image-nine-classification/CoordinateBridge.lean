import Classification
import ActionLaws
import Model

namespace NineAbelian
open ImageNine

/-- A bijective coding into nine numbers whose addition is precisely the
atlas's modular coordinate operation. -/
structure AtlasEncoding (G : Type*) [AddCommGroup G] where
  kind : Kind
  code : G ≃ Fin 9
  codeZero : (code 0).val = 0
  codeAdd : ∀ u v, (code (u+v)).val = plus kind (code u).val (code v).val

private def cyclicCode (u : ZMod 9) : Fin 9 := ⟨u.val, u.val_lt⟩

private def elmCodePt (u : ZMod 3 × ZMod 3) : Fin 9 :=
  ⟨3*u.1.val+u.2.val, by
      have h := u.1.val_lt
      have h' := u.2.val_lt
      omega⟩

private theorem cyclicCodeBij : Function.Bijective cyclicCode :=
  (Nat.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    exact ZMod.val_injective 9 (congrArg Fin.val h), by simp⟩

private theorem elmCodeBij : Function.Bijective elmCodePt :=
  (Nat.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : 3*a.val+b.val = 3*c.val+d.val := congrArg Fin.val h
    have hb := b.val_lt
    have hd := d.val_lt
    have h1 : a.val = c.val := by omega
    have h2 : b.val = d.val := by omega
    exact Prod.ext (ZMod.val_injective 3 h1) (ZMod.val_injective 3 h2), by
    simp⟩

noncomputable def cyclicEncoding : AtlasEncoding (ZMod 9) where
  kind := .cyc
  code := Equiv.ofBijective cyclicCode cyclicCodeBij
  codeZero := by change (0 : ZMod 9).val = 0; exact ZMod.val_zero
  codeAdd u v := by
    change (u+v).val = (u.val+v.val)%9
    exact ZMod.val_add u v

noncomputable def elementaryEncoding : AtlasEncoding (ZMod 3 × ZMod 3) where
  kind := .elm
  code := Equiv.ofBijective elmCodePt elmCodeBij
  codeZero := by change 3 * (0 : ZMod 3).val + (0 : ZMod 3).val = 0; simp
  codeAdd u v := by
    change 3*(u.1+v.1).val + (u.2+v.2).val =
      plus .elm (3*u.1.val+u.2.val) (3*v.1.val+v.2.val)
    have hu := u.2.val_lt
    have hv := v.2.val_lt
    simp only [ZMod.val_add, plus]
    have h₁ : (3*u.1.val+u.2.val)/3 = u.1.val := by omega
    have h₂ : (3*v.1.val+v.2.val)/3 = v.1.val := by omega
    have h₃ : (3*u.1.val+u.2.val)%3 = u.2.val := by omega
    have h₄ : (3*v.1.val+v.2.val)%3 = v.2.val := by omega
    rw [h₁,h₂,h₃,h₄]
    omega

variable {G : Type*} [AddCommGroup G]

def AtlasEncoding.comap {H : Type*} [AddCommGroup H]
    (C : AtlasEncoding H) (e : G ≃+ H) : AtlasEncoding G where
  kind := C.kind
  code := e.toEquiv.trans C.code
  codeZero := by change (C.code (e 0)).val = 0; rw [e.map_zero, C.codeZero]
  codeAdd u v := by
    change (C.code (e (u+v))).val = plus C.kind (C.code (e u)).val (C.code (e v)).val
    rw [e.map_add, C.codeAdd]

theorem card_nine_encoding (hc : Nat.card G = 9) : Nonempty (AtlasEncoding G) := by
  rcases card_nine_classification hc with h | h
  · obtain ⟨e⟩ := h
    exact ⟨cyclicEncoding.comap e⟩
  · obtain ⟨e⟩ := h
    exact ⟨elementaryEncoding.comap e⟩

/-- Atlas basis-change theorem can now start with a Mathlib automorphism
of the given nine-element group, not a hypothesis on residue tables. -/
theorem AtlasEncoding.normalizeAuto (C : AtlasEncoding G) (M : G ≃+ G)
    (hn : ∃ z : G, M z ≠ -z) (i j : G) (hij : i ≠ j) :
    ∃ n x y c d, (n,x,y) ∈ allReps C.kind ∧ Inv C.kind c ∧ Inv C.kind d ∧
      (∀ u : G, atPoint C.kind c (C.code (M u)).val =
         atPoint C.kind n (atPoint C.kind c (C.code u).val)) ∧
      Conjugates C.kind d n n ∧
      atPoint C.kind d (atPoint C.kind c (C.code i).val) = x ∧
      atPoint C.kind d (atPoint C.kind c (C.code j).val) = y := by
  let f (x : Nat) : Nat :=
    if h : x < 9 then (C.code (M (C.code.symm ⟨x,h⟩))).val else 0
  have hCode (z : G) : f (C.code z).val = (C.code (M z)).val := by
    simp [f, (C.code z).isLt]
  have hCodeInv (u : Nat) (hu : u < 9) : (C.code (C.code.symm ⟨u,hu⟩)).val = u := by simp
  have fzero : f 0 = 0 := by
    have h := hCode 0
    rw [M.map_zero, C.codeZero] at h
    exact h
  have hran (u : Nat) (hu : u < 9) : f u < 9 := by
    simp only [f, dif_pos hu]
    exact (C.code _).isLt
  have hinj (u v : Nat) (hu : u < 9) (hv : v < 9) (hh : f u = f v) : u = v := by
    simp only [f, dif_pos hu, dif_pos hv] at hh
    have h : (⟨u,hu⟩ : Fin 9) = ⟨v,hv⟩ :=
      C.code.symm.injective (M.injective (C.code.injective (Fin.ext hh)))
    exact congrArg Fin.val h
  have hadd : additive C.kind f := by
    intro u v hu hv
    let a := C.code.symm ⟨u,hu⟩
    let b := C.code.symm ⟨v,hv⟩
    change f (plus C.kind u v) = plus C.kind (f u) (f v)
    rw [← hCodeInv u hu, ← hCodeInv v hv]
    change f (plus C.kind (C.code a).val (C.code b).val) =
      plus C.kind (f (C.code a).val) (f (C.code b).val)
    rw [← C.codeAdd a b, hCode, hCode, hCode, M.map_add, C.codeAdd]
  have hne : ∃ a < 9, f a ≠ atPoint C.kind (neg C.kind) a := by
    obtain ⟨z,hz⟩ := hn
    refine ⟨(C.code z).val, (C.code z).isLt, ?_⟩
    intro h
    rw [hCode] at h
    have h' := negCorrect C.kind (C.code z).val (C.code z).isLt
    rw [← h, ← C.codeAdd, ← C.codeZero] at h'
    exact hz (eq_neg_of_add_eq_zero_right (C.code.injective (Fin.ext h')))
  have hii : (C.code i).val ≠ (C.code j).val := by
    intro hv
    exact hij (C.code.injective (Fin.ext hv))
  obtain ⟨n,x,y,c,d,hm,hc,hd,hcn,hdn,hi,hj⟩ :=
    normalizeAdditive C.kind f fzero hran hadd hinj hne _ _ (C.code i).isLt (C.code j).isLt hii
  exact ⟨n,x,y,c,d,hm,hc,hd,fun u => by
    simpa only [hCode] using hcn (C.code u).val (C.code u).isLt,hdn,hi,hj⟩

/-- End-to-end coordinate selection and indexed witnesses, with the two
separately treated graph branches excluded at the hypotheses. -/
theorem normalize_card_nine (hc : Nat.card G = 9) (M : G ≃+ G)
    (hn : ∃ z : G, M z ≠ -z) (i j : G) (hij : i ≠ j) :
    ∃ (C : AtlasEncoding G) (n x y c d : Nat),
      (n,x,y) ∈ allReps C.kind ∧ Inv C.kind c ∧ Inv C.kind d ∧
      (∀ u : G, atPoint C.kind c (C.code (M u)).val =
         atPoint C.kind n (atPoint C.kind c (C.code u).val)) ∧
      Conjugates C.kind d n n ∧
      atPoint C.kind d (atPoint C.kind c (C.code i).val) = x ∧
      atPoint C.kind d (atPoint C.kind c (C.code j).val) = y := by
  obtain ⟨C⟩ := card_nine_encoding hc
  obtain ⟨n,x,y,c,d,hm,hc,hd,ha,hb,hi,hj⟩ := C.normalizeAuto M hn i j hij
  exact ⟨C,n,x,y,c,d,hm,hc,hd,ha,hb,hi,hj⟩

#print axioms card_nine_encoding
#print axioms AtlasEncoding.normalizeAuto
#print axioms normalize_card_nine
end NineAbelian
