import MathProofs.SchreierDipole.Embedding
import MathProofs.SchreierDipole.Band
import MathProofs.SchreierDipole.Markings

namespace SchreierDipole.Strip

open Affine
universe u

theorem horizontal_zero {L : AddSubgroup Site} {w : ℕ} (c : ClearTo L 1 w)
    (i : ℤ) (a : i.natAbs ≤ w) (m : (i,0) ∈ L) : i = 0 := by
  rcases lt_trichotomy i 0 with h|h|h
  · exact False.elim (c (-i) (by omega) (by omega) 0 (by decide) (by decide) (L.neg_mem m))
  · exact h
  · exact False.elim (c i h (by omega) 0 (by decide) (by decide) m)

theorem separated_line {L : AddSubgroup Site} (c : ClearTo L 1 2) : Separated L .line := by
  intro b i j hi hj m
  simp only [Shape.allowed,decide_eq_true_eq] at hi hj
  have := horizontal_zero c (i-j) (by omega) m
  omega

theorem separated_rise {L : AddSubgroup Site} (c : ClearTo L 1 4) : Separated L .rise := by
  intro b i j hi hj m
  have := horizontal_zero c (i-j) (by cases b <;> simp [Shape.allowed] at hi hj <;> omega) m
  omega

theorem separated_band {L : AddSubgroup Site} (a : Along L ⟨0,2,3⟩)
    (c : ClearTo L 2 2) : Separated L .band := by
  have v : ((0,2) : Site) ∈ L := a.1
  have n : ((0,1) : Site) ∉ L := a.2 1 (by decide) (by decide)
  have exclude (i j : ℤ) (b : 0 < i) (t : i ≤ 2) (u : j.natAbs ≤ 1)
      (m : (i,j) ∈ L) : False := by
    by_cases h : j < 0
    · exact c i b t (j+2) (by omega) (by omega) (by simpa using L.add_mem m v)
    · exact c i b t j (by omega) (by omega) m
  have clear (i j : ℤ) (hi : i.natAbs ≤ 2) (hj : j.natAbs ≤ 1) (m : (i,j) ∈ L) :
      i = 0 ∧ j = 0 := by
    rcases lt_trichotomy i 0 with b|b|b
    · exact False.elim (exclude (-i) (-j) (by omega) (by omega) (by omega) (L.neg_mem m))
    · subst i
      refine ⟨rfl,?_⟩
      rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl|rfl|rfl
      · exact False.elim (n (L.neg_mem m))
      · rfl
      · contradiction
    · exact False.elim (exclude i j b (by omega) hj m)
  intro b i j hi hj m
  simp only [Shape.allowed,decide_eq_true_eq] at hi hj
  simp only [loc] at m
  split_ifs at m <;> simp only [Prod.mk_sub_mk] at m <;>
    have e := clear _ _ (by omega) (by omega) m <;> omega

structure Roots : Prop where
  line : Reject.{u} .line []
  rise : Reject.{u} .rise []
  band : Reject.{u} .band []

variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
  (H : Subgroup G) (x y : G)

theorem remaining (r : Roots.{u}) (proper : Proper H x y)
    (m : Remaining (periods H x y)) : Dyadic (Edge H x y) := by
  obtain ⟨s,hs,hr,hk,a,c⟩ := m
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact embedded H x y .line (by simp) r.line a.1 (separated_line c) (fun _ => proper)
  · exact embedded H x y .rise (by simp) r.rise a.1 (separated_rise (fun i hi b =>
      c i hi (le_trans b (by decide)))) (by simp)
  · exact (hk rfl).elim
  · exact embedded H x y .band (by simp) r.band a.1 (separated_band a (fun i hi b =>
      c i hi (le_trans b (by decide)))) (by simp)
  · exact (hr rfl).elim

theorem five (r : Roots.{u}) (h : Exact (periods H x y) (5,1,1)) :
    Dyadic (Edge H x y) := by
  have mem (p : Site) : p ∈ periods H x⁻¹ (y*x⁻¹) ↔ key (5,1,1) 0 = key (5,1,1) (Radius.swap p) := by
    change marked x⁻¹ (y*x⁻¹) p ∈ stabilizerImage H ↔ _
    rw [Radius.transport]
    have hx := h 0 (Radius.swap p)
    rw [sub_zero] at hx
    exact hx
  apply Radius.transfer H x y
  apply embedded H _ _ .rise (by simp) r.rise ((mem _).mpr (by decide)) _ (by simp)
  apply separated_rise
  intro i hi b j hj t
  rw [mem]
  simp [key,Radius.swap]
  omega

theorem six (r : Roots.{u}) (h : Exact (periods H x y) (2,0,3)) :
    Dyadic (Edge H x y) := by
  have mem (p : Site) : p ∈ periods H y x ↔ key (2,0,3) 0 = key (2,0,3) (Palette.flip p) := by
    change marked y x p ∈ stabilizerImage H ↔ _
    rw [show marked y x p = marked x y (Palette.flip p) from mul_comm _ _]
    have hx := h 0 (Palette.flip p)
    rw [sub_zero] at hx
    exact hx
  have a : Along (periods H y x) ⟨0,2,3⟩ := by
    refine ⟨(mem _).mpr (by decide),?_⟩
    change ∀ j : ℤ, 0 < j → j < 2 → _
    intro j hj t
    rw [mem,show j = 1 by omega]
    decide
  have c : ClearTo (periods H y x) 2 2 := by
    intro i hi b j hj t
    rw [mem]
    simp [key,Palette.flip]
    omega
  have z := embedded H y x .band (by simp) r.band a.1 (separated_band a c) (by simp)
  apply z.map id Function.injective_id
  rintro ⟨_ | _,s⟩ ⟨_ | _,t⟩ <;> simp [Edge, or_comm]

def Last (L : AddSubgroup Site) : Prop :=
  ∃ h ∈ ([(1,0,1),(1,0,2),(2,0,2),(2,1,2),(7,2,1)] : List Marking), Exact L h

theorem small (r : Roots.{u}) (h : Small (periods H x y)) :
    Dyadic (Edge H x y) ∨ Last (periods H x y) := by
  obtain ⟨m,hm,e⟩ := h
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr ⟨_,by decide,e⟩
  · exact .inr ⟨_,by decide,e⟩
  · exact .inr ⟨_,by decide,e⟩
  · exact .inr ⟨_,by decide,e⟩
  · exact .inl (five H x y r e)
  · exact .inl (six H x y r e)
  · exact .inr ⟨_,by decide,e⟩

def FinalCases (L : AddSubgroup Site) : Prop :=
  ∃ h ∈ ([(1,0,2),(2,0,2),(2,1,2),(7,2,1)] : List Marking), Exact L h

theorem drop_one {L : AddSubgroup Site} (h : Last L) :
    Exact L (1,0,1) ∨ FinalCases L := by
  obtain ⟨m,h,e⟩ := h
  rcases List.mem_cons.mp h with rfl|hm
  · exact .inl e
  · exact .inr ⟨m,hm,e⟩

end SchreierDipole.Strip
