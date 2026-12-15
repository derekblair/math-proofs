import MathProofs.PolyspacePoset.UnaryArithmetic

/-! Polynomial bounds on unary multiplication and powers
with a fixed natural exponent. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {X : Type} {W : Scope X} {f g : X → ℕ}

theorem Makes.mul (hf : Makes W f) (hg : Makes W g) : Makes W (fun x => f x*g x) := by
  obtain ⟨⟨a,pa,la⟩,cf⟩ := hf
  obtain ⟨⟨d,pd,ld⟩,cg⟩ := hg
  refine ⟨⟨_,pa.mul pd,fun x => Nat.mul_le_mul (la x) (ld x)⟩,?_⟩
  intro b hb
  obtain ⟨t,pt,p,hp⟩ := cf b hb
  obtain ⟨v,pv,q,hq⟩ := cg (b+2) (by omega)
  have loop := (pa.mul ((Poly.const 1).add ((Poly.const 1).add
    (pv.add (((Poly.const 3).mul pd).add (.const 1)))))).add (.const 1)
  refine ⟨_,(pt.add loop).add (((Poly.const 3).mul (pa.mul pd)).add (.const 1)),
    .seq (.seq p (productLoop b q)) (moveTo (b+1) b true),?_⟩
  intro x s z r
  have hc := r.2 (b+1) (by omega)
  have m := product_run (W.tape x) (q := q) (g := g x) (t := v (W.size x)) z (f x) hc
    (r.2 (b+2) (by omega)) (fun j k => hq x _ z ((r.next hb j).next (by omega) k))
  have w := fold_run (W.tape x) s z b 0 (f x*g x) hc true
  rw [show alter true 0 (f x*g x) = f x*g x from Nat.zero_add _] at w
  apply (Runs.seq (Runs.seq (hp x s z r) m) w).more
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (la x)
    have := ld x
    omega
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (la x) (ld x))) 1

theorem Makes.pow (hf : Makes W f) (i : ℕ) : Makes W (fun x => f x ^ i) := by
  induction i with
  | zero => simpa using Makes.const W 1
  | succ i ih => simpa only [pow_succ] using ih.mul hf

end PolyspacePoset.Store.Physical.Builder
