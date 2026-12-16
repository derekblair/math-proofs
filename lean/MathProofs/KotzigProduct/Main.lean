import MathProofs.KotzigProduct.Hall
import MathProofs.KotzigProduct.Lift

/-! The zero-sum cyclic product for arbitrary finite trees. -/
namespace KotzigProduct
open SimpleGraph

variable {A V : Type*} {q m : ℕ} [Finite A] [Finite V] [NeZero q] [NeZero m]
  {S : SimpleGraph A} {T : SimpleGraph V} {g : A → ZMod q} {f : V → ZMod m}

/-- Attach one rooted copy of T per residue of the core group. The slots
may repeat, subject only to zero sum of their core labels. The input orders
are forced by `Rho.order`, and the output order is their product. -/
theorem product (hs : S.IsTree) (ht : T.IsTree) (hg : Rho S g) (hf : Rho T f)
    (r : V) (a : ZMod q → A) (zero : (∑ i, g (a i)) = 0) :
    (attach S T r a).IsTree ∧
    Nat.card (attach S T r a).edgeSet = Nat.card S.edgeSet + q * Nat.card T.edgeSet ∧
    ∃ F : Vertex A (ZMod q) r → ZMod (m * q), Rho (attach S T r a) F ∧ Cyclic (attach S T r a) F := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite V
  obtain ⟨p,w,hw⟩ := (hall_iff (g ∘ a)).mp zero
  have odd : Odd q := ⟨_,hg.order.symm⟩
  have size : Nat.card (S.Dart ⊕ (ZMod q × T.Dart)) + 1 = m * q := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_zmod]
    calc
      _ = (Nat.card S.Dart + 1) + Nat.card T.Dart * q := by ring
      _ = m * q := by rw [hg.dart_count, ← hf.dart_count]; ring
  have rho : Rho (attach S T r a) (label T g f r a p) :=
    rho_of_enumeration (label_injective T r a p hg.injective hf.injective)
      _ (liftDart_surjective S T r a) size (lifted_injective r a ht hg hf odd w hw)
  have count : Nat.card (attach S T r a).edgeSet =
      Nat.card S.edgeSet + q * Nat.card T.edgeSet := by
    have e : 2 * (Nat.card S.edgeSet + q * Nat.card T.edgeSet) + 1 = m * q := calc
      _ = (2 * Nat.card S.edgeSet + 1) + 2 * Nat.card T.edgeSet * q := by ring
      _ = m * q := by rw [hg.order, ← hf.order]; ring
    have := rho.order
    omega
  exact ⟨attach_tree r a hs ht (by rw [Nat.card_zmod]; exact count), count, _, rho, rho.cyclic⟩

/-- In particular all copies may be attached at the same core vertex. -/
theorem product_same (hs : S.IsTree) (ht : T.IsTree) (hg : Rho S g) (hf : Rho T f)
    (r : V) (s : A) :
    (attach S T r (fun _ : ZMod q => s)).IsTree ∧
    ∃ F : Vertex A (ZMod q) r → ZMod (m * q),
      Rho (attach S T r (fun _ : ZMod q => s)) F ∧
      Cyclic (attach S T r (fun _ : ZMod q => s)) F := by
  have h := product hs ht hg hf r (fun _ => s) (by
    simp [ZMod.card, nsmul_eq_mul])
  exact ⟨h.1,h.2.2⟩

end KotzigProduct
