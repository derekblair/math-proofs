import MathProofs.HasseTreedepth.Programs

/-! # Natural outputs with polynomial bit length

The input measure is still the ordinary code size. The output is a
natural leaf. Polynomial bit length suffices for the arithmetic law,
even when the output does not have polynomial unary size.
-/

namespace HasseJump
open HasseTreedepth Param

def BitPT (M : CostModel) {A : Type} [Code A] (f : A → ℕ) : Prop :=
  PT M f ∧ PolyIn (fun x => (f x).size) csize

namespace BitPT
variable {A B : Type} [Code A] [Code B] {M : CostModel} {f g : A → ℕ}

theorem of_pts (h : PTS M f) : BitPT M f := by
  refine ⟨h.1,h.2.mono fun x => ?_⟩
  rw [csize_nat]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)

theorem pre {h : B → A} (p : BitPT M f) (q : PTS M h) : BitPT M fun x => f (h x) :=
  ⟨q.1.comp p.1 q.2,PolyIn.comp (f := h) p.2 q.2⟩

theorem of_eq (p : BitPT M f) (h : ∀ x, g x = f x) : BitPT M g :=
  ⟨p.1.of_eq h,p.2.mono fun x => by rw [h]⟩

theorem size_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size + 1 := by
  have ha : a < 2^a.size := Nat.size_le.mp le_rfl
  have hb : b < 2^b.size := Nat.size_le.mp le_rfl
  apply Nat.size_le.mpr
  rw [pow_succ,pow_add]
  have h := Nat.mul_lt_mul_of_pos_right ha (show 0 < 2^b.size from Nat.pow_pos (by decide))
  have := Nat.mul_le_mul_left a hb.le
  omega

theorem size_add (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  have ha : a < 2^(a.size+b.size) := Nat.size_le.mp (Nat.le_add_right _ _)
  have hb : b < 2^(a.size+b.size) := Nat.size_le.mp (Nat.le_add_left _ _)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem arith (o : Op) (p : BitPT M f) (q : BitPT M g)
    (h : ∀ a b, (o.eval a b).size ≤ a.size + b.size + 1) :
    BitPT M fun x => o.eval (f x) (g x) := by
  obtain ⟨u,run,pu⟩ := p.1.pair q.1
  have len := (p.2.add q.2).add (PolyIn.const 1)
  refine ⟨⟨_,M.comp run (M.arith o),pu.add ?_⟩,len.mono fun x => h _ _⟩
  exact (len.mul len).mono fun x => (pow_two _).le

theorem mul (p : BitPT M f) (q : BitPT M g) : BitPT M fun x => f x * g x :=
  arith .mul p q size_mul

theorem div (p : BitPT M f) (q : BitPT M g) : BitPT M fun x => f x / g x :=
  arith .div p q fun a b =>
    (Nat.size_le_size (Nat.div_le_self a b)).trans (by omega)

theorem mod (p : BitPT M f) (q : BitPT M g) : BitPT M fun x => f x % g x :=
  arith .mod p q fun a b =>
    (Nat.size_le_size (Nat.mod_le a b)).trans (by omega)

/-- A positive modulus also bounds the unary size of the result. -/
theorem residue (p : BitPT M f) (q : PTS M g) (pos : ∀ x, 0 < g x) :
    PTS M fun x => f x % g x := by
  refine ⟨(p.mod (of_pts q)).1,q.2.mono fun x => ?_⟩
  rw [csize_nat,csize_nat]
  exact Nat.succ_le_succ (Nat.mod_lt _ (pos x)).le

end BitPT
end HasseJump
