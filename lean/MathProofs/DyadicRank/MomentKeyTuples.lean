import MathProofs.DyadicRank.MomentKeyPalette

/-! Enumerate just the active coordinates. The bijection is needed
both for the ring value and for the instruction count, since a
gather over IDs can have a different order from one over sets. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset MomentShore
open Route (Input)
variable {n : ℕ} {I : Type} [DecidableEq I]
variable {D : Book n} {S : Finset (Key n)} {B C : Finset I}

abbrev Tuple (S : Finset (Key n)) (B C : Finset I) := ↥(B ∪ C) → ↥S

def get (a : Tuple S B C) (i : I) : Key n :=
  if hi : i ∈ B ∪ C then (a ⟨i,hi⟩).val else none

def decode (D : Book n) (a : Tuple S B C) (i : I) := D.read (get a i)

theorem get_valid (hs : none ∈ S) (hv : ∀ a ∈ S, D.Valid a) (a : Tuple S B C)
    (i : I) : D.Valid (get a i) := by
  apply hv
  unfold get
  split
  · exact Subtype.property _
  · exact hs

theorem decode_inj (h : D.Unique) (hv : ∀ a ∈ S, D.Valid a) :
    Function.Injective (decode (B := B) (C := C) (S := S) D) := by
  intro a b he
  funext i
  have hx := congrFun he i.val
  simp only [decode,get,dite_eq_left i.property] at hx
  exact Subtype.ext (h _ (hv _ (a i).property) _ (hv _ (b i).property) hx)

variable [Fintype I] {N : Input n} {s t : Finset (Fin n)}

theorem decode_mem (hc : S.image D.read = colors N s t B C) (a : Tuple S B C) :
    decode D a ∈ slates N s t B C := by
  have hm (i : I) : decode D a i ∈ colors N s t B C := by
    by_cases hi : i ∈ B ∪ C
    · rw [← hc,decode,get,dite_eq_left hi]
      exact mem_image_of_mem _ (a ⟨i,hi⟩).property
    · rw [decode,get,dite_eq_right hi,Book.blank]
      exact blank _ _ _ _ _
  refine mem_image.mpr ⟨fun i => ⟨_,hm i⟩,mem_univ _,?_⟩
  funext i
  by_cases hi : i ∈ B ∪ C
  · exact ite_eq_left hi
  · rw [ite_eq_right hi,decode,get,dite_eq_right hi,Book.blank]

theorem decode_onto (hc : S.image D.read = colors N s t B C)
    (u : I → Finset (Fin n)) (hu : u ∈ slates N s t B C) :
    ∃ a : Tuple S B C, decode D a = u := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hu
  have hx (i : I) : ∃ a : ↥S, D.read a = (f i).val := by
    have hm : (f i).val ∈ S.image D.read := by rw [hc]; exact (f i).property
    obtain ⟨x,he,hr⟩ := mem_image.mp hm
    exact ⟨⟨x,he⟩,hr⟩
  choose a ha using hx
  refine ⟨fun i => a i.val,?_⟩
  funext i
  by_cases hi : i ∈ B ∪ C
  · rw [decode,get,dite_eq_left hi,ite_eq_left hi]
    exact ha i
  · rw [decode,get,dite_eq_right hi,Book.blank,ite_eq_right hi]

theorem sum_tuples {R : Type} [AddCommMonoid R] (h : D.Unique)
    (hv : ∀ a ∈ S, D.Valid a) (hc : S.image D.read = colors N s t B C)
    (f : Tuple S B C → R) (g : (I → Finset (Fin n)) → R)
    (he : ∀ a, f a = g (decode D a)) :
    ∑ a, f a = ∑ u ∈ slates N s t B C, g u := by
  refine sum_bij (fun a _ => decode D a) (fun a _ => decode_mem hc a)
    (fun _ _ _ _ heq => decode_inj h hv heq) ?_ (fun a _ => he a)
  intro u hu
  obtain ⟨a,ha⟩ := decode_onto hc u hu
  exact ⟨a,mem_univ _,ha⟩

end DyadicRank.MomentKey
