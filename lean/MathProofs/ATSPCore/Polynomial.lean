import MathProofs.ATSPCore.Envelope

/-! A polynomial envelope with one exponent for the entire input
family. Addition, maximum and multiplication preserve the envelope. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def Poly (s f : X → ℕ) := ∃ e : ℕ, ∀ x, f x ≤ (s x + 2)^e

namespace Poly
variable {s f g : X → ℕ}

lemma mono (h : Poly s f) (e : ∀ x, g x ≤ f x) : Poly s g := by
  obtain ⟨u,a⟩ := h
  exact ⟨u,fun x => (e x).trans (a x)⟩

lemma input (e : ∀ x, f x ≤ s x) : Poly s f :=
  ⟨1,fun x => by rw [pow_one]; exact (e x).trans (Nat.le_add_right ..)⟩

lemma c (i : ℕ) : Poly s (fun _ => i) :=
  ⟨i,fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) i)⟩

lemma mul (h : Poly s f) (a : Poly s g) : Poly s (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := a
  exact ⟨i+j,fun x => by rw [pow_add]; exact Nat.mul_le_mul (hi x) (hj x)⟩

lemma power (h : Poly s f) (i : ℕ) : Poly s (fun x => f x ^ i) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j*i,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (hj x) i⟩

lemma join (h : Poly s f) (a : Poly s g) : Poly s (fun x => max (f x) (g x)) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := a
  exact ⟨max i j,fun x => max_le
    ((hi x).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    ((hj x).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))⟩

lemma add (h : Poly s f) (a : Poly s g) : Poly s (fun x => f x + g x) :=
  ((c 2).mul (h.join a)).mono (by intro x; omega)

end Poly

end ATSPCore.Meter
