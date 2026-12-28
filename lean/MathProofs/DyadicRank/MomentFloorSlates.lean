import MathProofs.DyadicRank.MomentLocalProgram

/-! All choices on the active coordinates really occur. Extend
with the blank on the others to obtain the reverse cardinal bound. -/
noncomputable section
namespace DyadicRank.MomentFloor
open Finset Tape.Formula
open MomentShore (slates colors blank partition)
open MomentLocal (letters)
variable {I V J : Type} [DecidableEq I] [Fintype I] [DecidableEq V]

theorem active_count (N : V → List V) (s t : Finset V) (B C : Finset I) :
    (slates N s t B C).card = (colors N s t B C).card ^ (B ∪ C).card := by
  let D := colors N s t B C
  let pad (u : ↥(B ∪ C) → ↥D) (i : I) :=
    if hi : i ∈ B ∪ C then (u ⟨i,hi⟩).val else (∅ : Finset V)
  have hinj : Function.Injective pad := by
    intro u v he
    funext i
    have hx := congrFun he i.val
    simp only [pad,dite_eq_left i.property] at hx
    exact Subtype.ext hx
  have hsub : univ.image pad ⊆ slates N s t B C := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    have hm (i : I) : pad u i ∈ D := by
      unfold pad
      split
      · exact Subtype.property _
      · exact blank _ _ _ _ _
    refine mem_image.mpr ⟨fun i => ⟨_,hm i⟩,mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ B ∪ C
    · exact ite_eq_left hi
    · simp only [ite_eq_right hi,pad,dite_eq_right hi]
  have h := card_le_card hsub
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_coe] at h
  exact le_antisymm (MomentTrace.active_bound _ _ _ _ _) h

def mult (A B : Finset I) (b : ℕ) :=
  if B = ∅ ∨ A \ B = ∅ then 1 else b^A.card

theorem split_count (N : V → List V) (vs : List V) {B A : Finset I} (hb : B ⊆ A) :
    (slates N (left vs).toFinset (right vs).toFinset B (A \ B)).card =
      mult A B (letters N vs) := by
  rw [active_count,(partition hb).1,colors,mult]
  split
  · rw [card_singleton,one_pow]
  · rfl

theorem repeat_le {T : Type} (s : Finset T) (f : T → Tape.Formula J) (z : ℕ)
    (h : ∀ u, z ≤ (f u).size) :
    s.card*z ≤ (gather s f).size+1 := by
  rw [size_gather]
  calc
    _ = ∑ _u ∈ s, z := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ u ∈ s, ((f u).size+1) := sum_le_sum fun u _ => (h u).trans (Nat.le_succ _)
    _ ≤ _ := (Nat.le_add_left _ _).trans (Nat.le_succ _)

end DyadicRank.MomentFloor
