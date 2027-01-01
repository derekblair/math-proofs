import MathProofs.HasseJump.Modulator

/-! # A common centre copy for consistently oriented stars

Each component may choose its own orientation. The choice is only
needed in the proof and is absent from the coded deletion list.
-/

namespace HasseJump
open HasseTreedepth Param Finset Relation PairGraph
variable {V : Type*} {lt : V → V → Prop} {A : Finset V}

def FourAfter (G : V → V → Prop) (A : Finset V) :=
  ∀ x y, x ∉ A → y ∉ A → ReflTransGen (surviving G A) x y →
    ∃ a b c, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧
      (x = a ∨ G x a) ∧ (a = b ∨ G a b) ∧ (b = c ∨ G b c) ∧ (c = y ∨ G c y)

def StarDeletion.Uniform (D : StarDeletion (HasseAdj lt) A) (side : V → Bool) :=
  ∀ x, x ∉ A → x ≠ D.center x →
    if side (D.center x) then Covers lt x (D.center x) else Covers lt (D.center x) x

variable {D : StarDeletion (HasseAdj lt) A} {side : V → Bool}

theorem StarDeletion.Uniform.radius (h : D.Uniform side) (x : Node V) (hx : x.1 ∉ A) :
    let z := (D.center x.1,side (D.center x.1))
    ∃ i : Bool, (x = (x.1,i) ∨ lifted lt x (x.1,i)) ∧
      ((x.1,i) = z ∨ lifted lt (x.1,i) z) := by
  rcases x with ⟨x,b⟩
  by_cases e : x = D.center x
  · refine ⟨b,Or.inl rfl,?_⟩
    change (x,b) = (D.center x,side (D.center x)) ∨
      lifted lt (x,b) (D.center x,side (D.center x))
    rw [← e]
    exact private_step _ _ _
  have spoke := h x hx e
  by_cases s : side (D.center x) = true
  · rw [ite_eq_left s] at spoke
    exact ⟨false,private_step _ _ _,Or.inr (copies_adj.mpr (Or.inl ⟨rfl,s,Or.inr spoke⟩))⟩
  · rw [ite_eq_right s] at spoke
    have lo := Bool.eq_false_iff.mpr s
    exact ⟨true,private_step _ _ _,Or.inr (copies_adj.mpr (Or.inr ⟨lo,rfl,Or.inr spoke⟩))⟩

theorem StarDeletion.Uniform.four (h : D.Uniform side) :
    FourAfter (lifted lt) (A ×ˢ univ) := by
  intro x y hx hy path
  obtain ⟨i,a,b⟩ := h.radius x (away.mp hx)
  obtain ⟨j,d,c⟩ := h.radius y (away.mp hy)
  have e := D.walk_center path
  rw [← e] at c
  exact ⟨(x.1,i),(D.center x.1,side (D.center x.1)),(y.1,j),
    away.mpr ((away (x := x)).mp hx),away.mpr (D.survives _ (away.mp hx)),
    away.mpr ((away (x := y)).mp hy),a,b,c.imp Eq.symm Or.symm,d.imp Eq.symm Or.symm⟩

theorem FourAfter.pull {W : Type*} (f : W ≃ V) {G : V → V → Prop} {H : W → W → Prop}
    {B : Finset W} (ha : ∀ x, x ∈ B ↔ f x ∈ A)
    (he : ∀ x y, H x y ↔ G (f x) (f y)) (h : FourAfter G A) : FourAfter H B := by
  intro x y hx hy path
  obtain ⟨a,b,c,walk⟩ := h _ _ (mt (ha _).mpr hx) (mt (ha _).mpr hy)
    (surviving_walk f ha he path)
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  obtain ⟨c,rfl⟩ := f.surjective c
  exact ⟨a,b,c,by simpa only [ha,he,f.injective.eq_iff] using walk⟩

theorem coded_four (P : PosetCode) (l : List ℕ)
    {D : StarDeletion (HasseAdj P.rel) (deletionSet P.N l)} {s : Fin P.N → Bool}
    (h : D.Uniform s) :
    FourAfter (HasseAdj (liftCode P).rel) (deletionSet (2*P.N) (doubleList l)) :=
  FourAfter.pull (copyE P).symm (copy_deleted P l) (copy_adj P) h.four

end HasseJump
