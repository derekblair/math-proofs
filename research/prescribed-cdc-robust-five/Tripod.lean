import FluxSemantics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace MarkedTreeCut

universe u v
variable {L : Type u} {C : Type v} [AddCommGroup C] [DecidableEq L]

def ZeroJoin (x y : Branch L) (C : Type v) [AddCommGroup C] : Prop :=
  ∃ a : C, ProfileFits x y a 0

/-- At a central vertex, rotating the glued root changes neither existence
of a zero flux nor the three locally assigned edge colors. -/
theorem reroot_once (charTwo : ∀ a : C, a+a=0) (x y z : Branch L) :
    ZeroJoin x (.fork y z) C → ZeroJoin y (.fork x z) C := by
  rintro ⟨c,f,g,hx,hy,hfg⟩
  cases hy with
  | @fork y₀ z₀ a b f₁ f₂ hy hz hab =>
    have hc : a ≠ 0 := color_nonzero hy
    have eqc : (a+b)+b=a := by rw [add_assoc,charTwo b,add_zero]
    have hn : (a+b)+b ≠ 0 := by rwa [eqc]
    have hw : Flow (.fork x z) ((a+b)+b) (f+f₂) := .fork hx hz hn
    rw [eqc] at hw
    exact ⟨a,f₁,f+f₂,hy,hw,by simpa only [add_left_comm f₁ f f₂] using hfg⟩

theorem reroot_iff (charTwo : ∀ a : C, a+a=0) (x y z : Branch L) :
    ZeroJoin x (.fork y z) C ↔ ZeroJoin y (.fork x z) C :=
  ⟨reroot_once charTwo x y z, reroot_once charTwo y x z⟩

section Counting
variable {Point : Type*} [DecidableEq Point]

/-- A fork is a union of two images of the child product. -/
theorem two_orientation_card (X Y : Finset Point)
    (m₁ m₂ : Point × Point → Point) :
    ((X ×ˢ Y).image m₁ ∪ (X ×ˢ Y).image m₂).card ≤ 2*X.card*Y.card := by
  calc
    _ ≤ ((X ×ˢ Y).image m₁).card + ((X ×ˢ Y).image m₂).card :=
      Finset.card_union_le _ _
    _ ≤ (X ×ˢ Y).card + (X ×ˢ Y).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Nat.mul_assoc, Nat.two_mul]

end Counting

/-- The finite result required of the census is narrowly stated: a ghost
with a thin arm has small thin arm and large opposite fork. Three
rotations certify a contradiction, since each of the two arms of
that opposite fork is itself an arm at the same vertex. -/
theorem no_ghost_tripod {S : Type*}
    (n : S → Nat) (thin : S → Prop) (fork : S → S → S) (ghost : S → S → Prop)
    (asymmetric_gap : ∀ x y, thin x → ghost x y → n x ≤ 8 ∧ 248 ≤ n y)
    (fork_bound : ∀ x y, n (fork x y) ≤ 2*n x*n y)
    (a b c : S) (ha : thin a) (hb : thin b) (hc : thin c)
    (ga : ghost a (fork b c)) (gb : ghost b (fork a c)) (gc : ghost c (fork a b)) :
    False := by
  obtain ⟨_,large⟩ := asymmetric_gap a (fork b c) ha ga
  obtain ⟨smallB,_⟩ := asymmetric_gap b (fork a c) hb gb
  obtain ⟨smallC,_⟩ := asymmetric_gap c (fork a b) hc gc
  have small : 2*n b*n c ≤ 2*8*8 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 smallB) smallC
  have contradiction := Nat.le_trans large (Nat.le_trans (fork_bound b c) small)
  omega

#print axioms reroot_iff
#print axioms two_orientation_card
#print axioms no_ghost_tripod

end MarkedTreeCut
