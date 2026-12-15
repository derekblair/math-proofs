import MathProofs.KotzigProduct.Imports

/-! Signed differences of the two orientations of each edge. -/
namespace KotzigProduct
open SimpleGraph Function

variable {V : Type*} {m : ℕ}

def diff (G : SimpleGraph V) (f : V → ZMod m) (e : G.Dart) := f e.snd - f e.fst

/-- Each nonzero residue occurs exactly once, counting both directions. -/
structure Rho (G : SimpleGraph V) (f : V → ZMod m) : Prop where
  injective : Injective f
  distinct : Injective (diff G f)
  covers : ∀ z, z ≠ 0 → ∃ e, diff G f e = z

variable {G : SimpleGraph V} {f : V → ZMod m}

theorem diff_ne (hf : Injective f) (e : G.Dart) : diff G f e ≠ 0 :=
  sub_ne_zero.mpr (hf.ne e.snd_ne_fst)

theorem except_card (x : V) [Finite V] : Nat.card {y : V // y ≠ x} + 1 = Nat.card V := by
  classical
  let := Fintype.ofFinite V
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun y => y = x), Fintype.card_subtype_eq]
  omega

theorem dart_card [Finite V] (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
    edgeFinset_card, Nat.card_eq_fintype_card]

theorem Rho.dart_count [NeZero m] (h : Rho G f) : Nat.card G.Dart + 1 = m := by
  let d (e : G.Dart) : {z : ZMod m // z ≠ 0} := ⟨diff G f e, diff_ne h.injective e⟩
  have bij : Bijective d := by
    refine ⟨fun _ _ he => h.distinct (congrArg Subtype.val he), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨e,he⟩ := h.covers z hz
    exact ⟨e,Subtype.ext he⟩
  rw [Nat.card_congr (Equiv.ofBijective d bij), except_card,
    Nat.card_eq_fintype_card, ZMod.card]

theorem Rho.order [Finite V] [NeZero m] (h : Rho G f) :
    2 * Nat.card G.edgeSet + 1 = m := by
  rw [← dart_card, h.dart_count]

/-- Certify a labeling by enumerating all oriented edges. The count and
injectivity on the enumeration imply coverage of every nonzero residue. -/
theorem rho_of_enumeration [NeZero m] {E : Type*} [Finite E] (hf : Injective f)
    (L : E → G.Dart) (onto : Surjective L) (size : Nat.card E + 1 = m)
    (sep : Injective (diff G f ∘ L)) : Rho G f := by
  classical
  let := Fintype.ofFinite E
  refine ⟨hf, ?_, ?_⟩
  · intro u v h
    obtain ⟨x,rfl⟩ := onto u
    obtain ⟨y,rfl⟩ := onto v
    exact congrArg L (sep h)
  · let d (e : E) : {z : ZMod m // z ≠ 0} := ⟨diff G f (L e), diff_ne hf _⟩
    have bij : Bijective d := by
      refine (Fintype.bijective_iff_injective_and_card d).mpr
        ⟨fun _ _ he => sep (congrArg Subtype.val he), ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      apply Nat.add_right_cancel (m := 1)
      rw [size, except_card, Nat.card_eq_fintype_card, ZMod.card]
    intro z hz
    obtain ⟨e,he⟩ := bij.2 ⟨z,hz⟩
    exact ⟨L e,congrArg Subtype.val he⟩

/-- Every unordered edge of the complete graph has a unique translate
and a unique edge of the original graph giving rise to it. -/
def Cyclic (G : SimpleGraph V) (f : V → ZMod m) : Prop :=
  ∀ x y : ZMod m, x ≠ y → ∃! t : ZMod m × G.edgeSet,
    Sym2.map (fun v => t.1 + f v) t.2.val = s(x,y)

theorem Rho.cyclic (h : Rho G f) : Cyclic G f := by
  intro x y ne
  obtain ⟨e,he⟩ := h.covers (y - x) (sub_ne_zero.mpr ne.symm)
  refine ⟨(x - f e.fst,⟨e.edge,e.edge_mem⟩), ?_, ?_⟩
  · change s(x - f e.fst + f e.fst, x - f e.fst + f e.snd) = s(x,y)
    have ey : x - f e.fst + f e.snd = y := by
      rw [show x - f e.fst + f e.snd = x + diff G f e by unfold diff; abel, he]
      abel
    rw [sub_add_cancel, ey]
  · rintro ⟨z,⟨b,hb⟩⟩ eq
    induction b using Sym2.inductionOn with
    | _ u v =>
      change s(z + f u,z + f v) = s(x,y) at eq
      have orient : ∃ d : G.Dart, d.edge = s(u,v) ∧ z + f d.fst = x ∧ z + f d.snd = y := by
        have uv := G.mem_edgeSet.mp hb
        rcases Sym2.eq_iff.mp eq with hxy | hyx
        · exact ⟨⟨(u,v),uv⟩,rfl,hxy⟩
        · exact ⟨⟨(v,u),uv.symm⟩,Sym2.eq_swap,hyx.2,hyx.1⟩
      obtain ⟨d,de,hx,hy⟩ := orient
      have same : d = e := by
        apply h.distinct
        rw [he, ← hx, ← hy]
        unfold diff
        abel
      subst d
      exact Prod.ext (eq_sub_iff_add_eq.mpr hx) (Subtype.ext de.symm)

end KotzigProduct
