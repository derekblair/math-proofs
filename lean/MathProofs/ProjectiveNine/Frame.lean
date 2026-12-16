import MathProofs.ProjectiveNine.Charge
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

namespace ProjectiveNine
open Finset

/-- Incidence data of a polyhedral cubic map. A vertex carries a triangle
of the dual. Every pair of dual vertices occurs in zero or two triangles. -/
structure Frame (F V : Type) [DecidableEq F] [DecidableEq V] where
  rim : F → Finset V
  star : V → Finset F
  inc : ∀ {x f}, f ∈ star x ↔ x ∈ rim f
  cubic : ∀ x, (star x).card = 3
  meet : ∀ {x f g}, f ≠ g → x ∈ rim f → x ∈ rim g →
    ∃ y, x ≠ y ∧ rim f ∩ rim g = {x,y}
  proper : ∀ {x y f g h}, f ≠ g → f ≠ h → g ≠ h →
    x ∈ rim f → x ∈ rim g → x ∈ rim h →
    y ∈ rim f → y ∈ rim g → y ∈ rim h → x = y
  length : ∀ f, 3 ≤ (rim f).card

variable {F V : Type} [DecidableEq F] [DecidableEq V]
namespace Frame
variable (M : Frame F V)

def Adj (x y : V) : Prop :=
  x ≠ y ∧ ∃ f g, f ≠ g ∧ x ∈ M.rim f ∧ x ∈ M.rim g ∧ y ∈ M.rim f ∧ y ∈ M.rim g

theorem symm {x y : V} (e : M.Adj x y) : M.Adj y x := by
  obtain ⟨h,f,g,d,a,b,c,t⟩ := e
  exact ⟨h.symm,f,g,d,c,t,a,b⟩

theorem sectors (x : V) :
    ∃ f g h, f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ M.star x = {f,g,h} :=
  card_eq_three.mp (M.cubic x)

theorem sorted (k : F → ℕ) (x : V) :
    ∃ f g h, k f ≤ k g ∧ k g ≤ k h ∧ f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ M.star x = {f,g,h} := by
  obtain ⟨a,b,c,d,e,f,t⟩ := M.sectors x
  have p : k a ≤ k b ∧ k b ≤ k c ∨ k a ≤ k c ∧ k c ≤ k b ∨
      k b ≤ k a ∧ k a ≤ k c ∨ k b ≤ k c ∧ k c ≤ k a ∨
      k c ≤ k a ∧ k a ≤ k b ∨ k c ≤ k b ∧ k b ≤ k a := by omega
  rcases p with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact ⟨a,b,c,l,r,d,e,f,t⟩
  · exact ⟨a,c,b,l,r,e,d,f.symm,by rw [t]; ext; simp; tauto⟩
  · exact ⟨b,a,c,l,r,d.symm,f,e,by rw [t]; ext; simp; tauto⟩
  · exact ⟨b,c,a,l,r,f,d.symm,e.symm,by rw [t]; ext; simp; tauto⟩
  · exact ⟨c,a,b,l,r,e.symm,f.symm,d,by rw [t]; ext; simp; tauto⟩
  · exact ⟨c,b,a,l,r,f.symm,e.symm,d.symm,by rw [t]; ext; simp; tauto⟩

theorem opposite {x f g} (ne : f ≠ g) (a : x ∈ M.rim f) (b : x ∈ M.rim g) :
    ∃ y, x ≠ y ∧ M.rim f ∩ M.rim g = {x,y} ∧ y ∈ M.rim f ∧ y ∈ M.rim g := by
  obtain ⟨y,n,h⟩ := M.meet ne a b
  have u : y ∈ M.rim f ∩ M.rim g := by rw [h]; simp
  exact ⟨y,n,h,mem_inter.mp u⟩

theorem cap (f g : F) (d : f ≠ g) : (M.rim f ∩ M.rim g).card ≤ 2 := by
  by_cases h : (M.rim f ∩ M.rim g).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,n,e⟩ := M.meet d (mem_inter.mp hx).1 (mem_inter.mp hx).2
    simp [e,n]
  · simp [not_nonempty_iff_eq_empty.mp h]

end Frame

/-- Restrict a set of vertices to its unmarked members. -/
def countU (U s : Finset V) := (s ∩ U).card

def shade (U : Finset V) (v : V) : ℕ := if v ∈ U then 1 else 0

theorem shade_le (U : Finset V) (v : V) : shade U v ≤ 1 := by unfold shade; split <;> decide

theorem addU (U s t : Finset V) :
    countU U (s ∪ t) + countU U (s ∩ t) = countU U s + countU U t := by
  unfold countU
  rw [union_inter_distrib_right,show s ∩ t ∩ U = s ∩ U ∩ (t ∩ U) by ext; simp]
  exact card_union_add_card_inter _ _

theorem pairU {x y : V} (U : Finset V) (d : x ≠ y) :
    countU U {x,y} = shade U x + shade U y := by
  have e := addU U {x} {y}
  simp [countU,shade,d, singleton_inter] at e ⊢
  split_ifs at * <;> simp_all

end ProjectiveNine
