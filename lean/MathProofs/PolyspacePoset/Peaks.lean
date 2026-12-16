import MathProofs.PolyspacePoset.Selection

/-! Counting a last occurrence in a specified subset. The older
event may depend arbitrarily on the relative order of the other
labels in that subset. Labels outside it may be interleaved freely. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {P S : Finset α} {x : α} {v : List α}

theorem snoc_sum (hp : P.Nonempty) (F : List α → ℚ) :
    ∑ v ∈ arrangements P, F v =
      ∑ z ∈ P, ∑ u ∈ arrangements (P.erase z), F (u ++ [z]) := by
  symm
  rw [sum_sigma' P (fun z => arrangements (P.erase z))]
  apply sum_bij (fun p _ => p.2 ++ [p.1])
  · rintro ⟨z,u⟩ h
    obtain ⟨hz,hu⟩ := mem_sigma.mp h
    obtain ⟨hn,e⟩ := mem_arrangements.mp hu
    have no : z ∉ u := by rw [← List.mem_toFinset,e]; simp
    apply mem_arrangements.mpr
    exact ⟨List.nodup_append.mpr ⟨hn,by simp,by simp; grind⟩,by simp [e,insert_erase hz]⟩
  · rintro ⟨a,u⟩ _ ⟨b,w⟩ _ e
    have k := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq,
      List.reverse_inj] at k
    obtain ⟨rfl,rfl⟩ := k
    rfl
  · intro w hw
    obtain ⟨hn,e⟩ := mem_arrangements.mp hw
    induction w using List.reverseRecOn with
    | nil => simp [← e] at hp
    | append_singleton u z _ =>
      have f : insert z u.toFinset = P := by simpa using e
      have no : z ∉ u := fun m => (List.nodup_append.mp hn).2.2 z m z (by simp) rfl
      have m : z ∈ P := f ▸ mem_insert_self ..
      refine ⟨⟨z,u⟩,mem_sigma.mpr ⟨m,mem_arrangements.mpr ⟨(List.nodup_append.mp hn).1,?_⟩⟩,rfl⟩
      rw [← f,erase_insert (by simpa using no)]
  · intros; rfl

def peak (S : Finset α) (x : α) (v : List α) :=
  ∀ y ∈ S, y ≠ x → v.idxOf y < v.idxOf x

instance (S : Finset α) (x : α) (v : List α) : Decidable (peak S x v) := by
  unfold peak
  infer_instance

def LocalOn (S : Finset α) (F : List α → ℚ) :=
  ∀ u v, (∀ y ∈ S, u.idxOf y = v.idxOf y) → F u = F v

def peakStep (S : Finset α) (x : α) (F : List α → ℚ) (v : List α) :=
  if peak S x v then F v else 0

theorem peak_snoc {F : List α → ℚ} (loc : LocalOn (S.erase x) F)
    (hx : x ∈ S) (sub : S ⊆ P) {z : α} (hv : v ∈ arrangements (P.erase z)) :
    peakStep S x F (v ++ [z]) =
      if z = x then F v else if z ∈ S then 0 else peakStep S x F v := by
  have e := (mem_arrangements.mp hv).2
  have no : z ∉ v := by rw [← List.mem_toFinset,e]; simp
  have mem (y) (hy : y ∈ S) (ne : y ≠ z) : y ∈ v :=
    List.mem_toFinset.mp (e.symm ▸ mem_erase.mpr ⟨ne,sub hy⟩)
  have last : (v ++ [z]).idxOf z = v.length := by simp [List.idxOf_append,no]
  by_cases eq : z = x
  · subst z
    have h : peak S x (v ++ [x]) := by
      intro y hy ne
      rw [last,List.idxOf_append_of_mem (mem y hy ne)]
      exact List.idxOf_lt_length_iff.mpr (mem y hy ne)
    rw [ite_eq_left rfl,peakStep,ite_eq_left h]
    exact loc _ _ fun y hy => List.idxOf_append_of_mem
      (mem y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
  rw [ite_eq_right eq]
  have mx := mem x hx (Ne.symm eq)
  by_cases h : z ∈ S
  · have k : ¬peak S x (v ++ [z]) := by
      intro t
      have r := t z h eq
      rw [last,List.idxOf_append_of_mem mx] at r
      exact (List.idxOf_lt_length_iff.mpr mx).not_ge r.le
    rw [ite_eq_left h,peakStep,ite_eq_right k]
  have same (y) (hy : y ∈ S) := List.idxOf_append_of_mem (l₂ := [z])
    (mem y hy (by rintro rfl; contradiction))
  have k : peak S x (v ++ [z]) ↔ peak S x v := by
    unfold peak
    simp only [same x hx]
    exact ⟨fun t y hy ne => (same y hy) ▸ t y hy ne,
      fun t y hy ne => by rw [same y hy]; exact t y hy ne⟩
  simp only [ite_eq_right h,peakStep,k,loc (v++[z]) v (fun y hy => same y (mem_erase.mp hy).2)]

end PolyspacePoset.Volume
